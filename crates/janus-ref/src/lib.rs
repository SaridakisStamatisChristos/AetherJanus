#![forbid(unsafe_code)]
use janus_ir::{Instr, Value, VerifiedProgram, sha256};
use serde::Serialize;
use std::collections::BTreeMap;

pub const MAX_FUEL: u64 = 1_000_000;
pub const MAX_TAPE: usize = 1_000_000;
pub const MAX_OUTPUT: usize = 100_000;
// Conservative logical snapshot allowance; not an RSS guarantee.
pub const HISTORY_BYTES: usize = 256 * 1024 * 1024;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub enum Fault { Overflow, DivideByZero, InvalidShift, Address, TapeExhausted, TapeMismatch }
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub enum Status { Running, Halted, Fault(Fault), AssertFailed, FuelExhausted }
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct Item { pub channel: u32, pub value: Value }
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct State {
    program_digest:[u8;32], tape_digest:[u8;32],
    pub pc:u32, pub registers:Vec<Value>, pub heap:BTreeMap<u32,Value>,
    pub cursor:u64, pub output:Vec<Item>, pub step:u64, pub fuel:u64, pub status:Status,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error { InvalidInitial, Limit, Invariant, Terminal }
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize)]
pub enum Location { Register(u32), Heap(u32), Cursor }
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Event { pub pc:u32, pub reads:Vec<(Location,Value)>, pub writes:Vec<(Location,Value)>, pub emitted:Option<Item>, pub status:Status }
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Trace { pub states:Vec<State>, pub events:Vec<Event> }

pub struct Machine { program:VerifiedProgram, tape:Vec<Item>, tape_digest:[u8;32] }
impl Machine {
    pub fn new(program:VerifiedProgram,tape:Vec<Item>)->Result<Self,Error>{
        if tape.len()>MAX_TAPE {return Err(Error::Limit);}
        let mut bytes=b"janus:tape:v1\0".to_vec();
        bytes.extend((tape.len() as u64).to_be_bytes());
        for item in &tape { item.encode(&mut bytes); }
        Ok(Self{program,tape,tape_digest:sha256(&bytes)})
    }
    pub fn program(&self)->&VerifiedProgram{&self.program}
    pub fn tape(&self)->&[Item]{&self.tape}
    pub fn initial(&self,registers:Option<Vec<Value>>,mut heap:BTreeMap<u32,Value>,fuel:u64)->Result<State,Error>{
        let p=self.program.program();
        if fuel>MAX_FUEL{return Err(Error::Limit);}
        let registers=registers.unwrap_or_else(||p.registers.iter().map(|t|t.zero()).collect());
        if registers.len()!=p.registers.len() || registers.iter().zip(&p.registers).any(|(v,t)|v.ty()!=*t) ||
            heap.iter().any(|(k,v)|*k>=p.heap.capacity||v.ty()!=p.heap.ty){return Err(Error::InvalidInitial);}
        heap.retain(|_,v|*v!=p.heap.default);
        Ok(State{program_digest:self.program.digest(),tape_digest:self.tape_digest,pc:0,registers,heap,cursor:0,output:vec![],step:0,fuel,status:if fuel==0{Status::FuelExhausted}else{Status::Running}})
    }
    pub fn validate(&self,s:&State)->Result<(),Error>{
        let p=self.program.program();
        if s.program_digest!=self.program.digest() || s.tape_digest!=self.tape_digest || s.registers.len()!=p.registers.len() || s.registers.iter().zip(&p.registers).any(|(v,t)|v.ty()!=*t) ||
           s.heap.iter().any(|(k,v)|*k>=p.heap.capacity||v.ty()!=p.heap.ty||*v==p.heap.default) ||
           s.pc as usize>=p.instructions.len() || s.cursor>self.tape.len() as u64 ||
           s.output.len()>MAX_OUTPUT || s.output.iter().any(|o|p.channels.get(o.channel as usize).map(|c|c.ty)!=Some(o.value.ty())) || s.fuel>MAX_FUEL || s.step.checked_add(s.fuel).is_none() ||
           (s.status==Status::Running && s.fuel==0) {return Err(Error::Invariant);}
        Ok(())
    }
    pub fn step(&self,s:&State)->Result<(State,Event),Error>{
        self.validate(s)?;
        if s.status!=Status::Running{return Err(Error::Terminal);}
        let p=self.program.program();
        let i=&p.instructions[s.pc as usize];
        let mut n=s.clone();
        let mut e=Event{pc:s.pc,reads:vec![],writes:vec![],emitted:None,status:Status::Running};
        let mut next_pc=s.pc+1;
        let mut status=Status::Running;
        macro_rules! read {($r:expr)=>{{let r=$r;let v=s.registers[r as usize];e.reads.push((Location::Register(r),v));v}};}
        macro_rules! write {($r:expr,$v:expr)=>{{let v=$v;n.registers[$r as usize]=v;e.writes.push((Location::Register($r),v));}};}
        use Instr::*;
        match *i {
            Nop{..}=>{}, Const{dst,value}=>write!(dst,value), Mov{dst,src}=>{let v=read!(src);write!(dst,v);},
            Add{dst,lhs,rhs}|Sub{dst,lhs,rhs}|Mul{dst,lhs,rhs}|Div{dst,lhs,rhs}|Rem{dst,lhs,rhs}=>{
                let a=read!(lhs);let b=read!(rhs);
                match arithmetic(i,a,b)?{Ok(v)=>write!(dst,v),Err(f)=>status=Status::Fault(f)}
            },
            Neg{dst,src}=>{let Value::I64(v)=read!(src) else{return Err(Error::Invariant);};match v.checked_neg(){Some(x)=>write!(dst,Value::I64(x)),None=>status=Status::Fault(Fault::Overflow)}},
            And{dst,lhs,rhs}|Or{dst,lhs,rhs}|Xor{dst,lhs,rhs}=>{
                let a=read!(lhs);let b=read!(rhs);
                macro_rules! bit {($a:expr,$b:expr)=>{match i{And{..}=>$a&$b,Or{..}=>$a|$b,_=>$a^$b}};}
                let v=match(a,b){(Value::Bool(a),Value::Bool(b))=>Value::Bool(bit!(a,b)),(Value::I64(a),Value::I64(b))=>Value::I64(bit!(a,b)),(Value::U64(a),Value::U64(b))=>Value::U64(bit!(a,b)),_=>return Err(Error::Invariant)};
                write!(dst,v);
            },
            Not{dst,src}=>{let v=match read!(src){Value::Bool(x)=>Value::Bool(!x),Value::I64(x)=>Value::I64(!x),Value::U64(x)=>Value::U64(!x)};write!(dst,v);},
            Shl{dst,value,count}|Shr{dst,value,count}=>{
                let v=read!(value);let Value::U64(c)=read!(count) else{return Err(Error::Invariant);};
                if c>=64{status=Status::Fault(Fault::InvalidShift);}else{
                    let left=matches!(i,Shl{..});
                    let v=match v{Value::I64(x)=>Value::I64(if left{x<<c}else{x>>c}),Value::U64(x)=>Value::U64(if left{x<<c}else{x>>c}),_=>return Err(Error::Invariant)};
                    write!(dst,v);
                }
            },
            Eq{dst,lhs,rhs}|Ne{dst,lhs,rhs}|Lt{dst,lhs,rhs}|Le{dst,lhs,rhs}|Gt{dst,lhs,rhs}|Ge{dst,lhs,rhs}=>{
                let a=read!(lhs);let b=read!(rhs);
                let cmp=match(a,b){(Value::I64(a),Value::I64(b))=>a.cmp(&b),(Value::U64(a),Value::U64(b))=>a.cmp(&b),(Value::Bool(a),Value::Bool(b))=>a.cmp(&b),_=>return Err(Error::Invariant)};
                let v=match i{Eq{..}=>cmp.is_eq(),Ne{..}=>!cmp.is_eq(),Lt{..}=>cmp.is_lt(),Le{..}=>!cmp.is_gt(),Gt{..}=>cmp.is_gt(),_=>!cmp.is_lt()};
                write!(dst,Value::Bool(v));
            },
            Select{dst,cond,yes,no}=>{let Value::Bool(c)=read!(cond)else{return Err(Error::Invariant);};let a=read!(yes);let b=read!(no);write!(dst,if c{a}else{b});},
            Load{dst,index}=>{let Value::U64(a)=read!(index)else{return Err(Error::Invariant);};if a>=u64::from(p.heap.capacity){status=Status::Fault(Fault::Address);}else{let a=a as u32;let v=s.heap.get(&a).copied().unwrap_or(p.heap.default);e.reads.push((Location::Heap(a),v));write!(dst,v);}},
            Store{index,src}=>{let Value::U64(a)=read!(index)else{return Err(Error::Invariant);};let v=read!(src);if a>=u64::from(p.heap.capacity){status=Status::Fault(Fault::Address);}else{let a=a as u32;if v==p.heap.default{n.heap.remove(&a);}else{n.heap.insert(a,v);}e.writes.push((Location::Heap(a),v));}},
            Read{dst,channel}=>{
                e.reads.push((Location::Cursor,Value::U64(s.cursor)));
                match self.tape.get(s.cursor as usize){
                    None=>status=Status::Fault(Fault::TapeExhausted),
                    Some(t) if t.channel!=channel||t.value.ty()!=p.channels[channel as usize].ty=>status=Status::Fault(Fault::TapeMismatch),
                    Some(t)=>{write!(dst,t.value);n.cursor+=1;e.writes.push((Location::Cursor,Value::U64(n.cursor)));},
                }
            },
            Emit{channel,src}=>{let v=read!(src);if n.output.len()>=MAX_OUTPUT{return Err(Error::Limit);}let t=Item{channel,value:v};n.output.push(t);e.emitted=Some(t);},
            Jmp{target}=>next_pc=target,
            Br{cond,yes,no}=>{let Value::Bool(c)=read!(cond)else{return Err(Error::Invariant);};next_pc=if c{yes}else{no};},
            Assert{cond}=>{let Value::Bool(c)=read!(cond)else{return Err(Error::Invariant);};if !c{status=Status::AssertFailed;}},
            Halt{..}=>status=Status::Halted,
        }
        n.step=s.step.checked_add(1).ok_or(Error::Limit)?;n.fuel=s.fuel-1;
        n.pc=if status==Status::Running{next_pc}else{s.pc};
        n.status=if status==Status::Running&&n.fuel==0{Status::FuelExhausted}else{status};
        e.status=n.status;
        Ok((n,e))
    }
    pub fn run(&self,initial:State)->Result<Trace,Error>{
        let (trace,error)=self.run_recoverable(initial)?;
        match error {Some(e)=>Err(e),None=>Ok(trace)}
    }
    /// A valid prefix is preserved when a host limit interrupts execution.
    pub fn run_recoverable(&self,initial:State)->Result<(Trace,Option<Error>),Error>{
        self.run_with_history_budget(initial,HISTORY_BYTES)
    }
    pub fn run_with_history_budget(&self,initial:State,budget:usize)->Result<(Trace,Option<Error>),Error>{
        self.validate(&initial)?;
        fn size(s:&State)->usize{128+s.registers.len()*32+s.heap.len()*64+s.output.len()*32}
        let mut used=size(&initial);if used>budget{return Err(Error::Limit);}
        let mut t=Trace{states:vec![initial],events:vec![]};
        while t.states.last().ok_or(Error::Invariant)?.status==Status::Running{
            let (n,e)=match self.step(t.states.last().ok_or(Error::Invariant)?){Ok(x)=>x,Err(e)=>return Ok((t,Some(e)))};
            used=match used.checked_add(size(&n)+128+(e.reads.len()+e.writes.len())*32){Some(x) if x<=budget=>x,_=>return Ok((t,Some(Error::Limit)))};
            t.states.push(n);t.events.push(e);
        }
        Ok((t,None))
    }
}
fn arithmetic(i:&Instr,a:Value,b:Value)->Result<Result<Value,Fault>,Error>{
    macro_rules! checked {($a:expr,$b:expr,$variant:path)=>{{
        if matches!(i,Instr::Div{..}|Instr::Rem{..})&&$b==0{Err(Fault::DivideByZero)}else{
            let x=match i{Instr::Add{..}=>$a.checked_add($b),Instr::Sub{..}=>$a.checked_sub($b),Instr::Mul{..}=>$a.checked_mul($b),Instr::Div{..}=>$a.checked_div($b),Instr::Rem{..}=>$a.checked_rem($b),_=>return Err(Error::Invariant)};
            x.map($variant).ok_or(Fault::Overflow)
        }
    }};}
    Ok(match(a,b){(Value::I64(a),Value::I64(b))=>checked!(a,b,Value::I64),(Value::U64(a),Value::U64(b))=>checked!(a,b,Value::U64),_=>return Err(Error::Invariant)})
}

impl Item {
    fn encode(self, b:&mut Vec<u8>){ b.extend(self.channel.to_be_bytes());self.value.encode(b); }
}
impl State {
    pub fn context(&self)->([u8;32],[u8;32]){(self.program_digest,self.tape_digest)}
    pub fn canonical_bytes(&self)->Vec<u8>{
        let mut b=b"janus:state:v1\0".to_vec();
        b.extend(self.program_digest);b.extend(self.tape_digest);b.extend(self.pc.to_be_bytes());
        b.extend((self.registers.len() as u64).to_be_bytes());
        for v in &self.registers{v.encode(&mut b);}
        b.extend((self.heap.len() as u64).to_be_bytes());
        for (k,v) in &self.heap{b.extend(k.to_be_bytes());v.encode(&mut b);}
        b.extend(self.cursor.to_be_bytes());b.extend((self.output.len() as u64).to_be_bytes());
        for o in &self.output{o.encode(&mut b);}
        b.extend(self.step.to_be_bytes());b.extend(self.fuel.to_be_bytes());
        match self.status{
            Status::Running=>b.push(0),Status::Halted=>b.push(1),Status::AssertFailed=>b.push(2),Status::FuelExhausted=>b.push(3),
            Status::Fault(f)=>{b.push(4);b.push(match f{Fault::Overflow=>0,Fault::DivideByZero=>1,Fault::InvalidShift=>2,Fault::Address=>3,Fault::TapeExhausted=>4,Fault::TapeMismatch=>5});}
        }
        b
    }
    pub fn digest(&self)->[u8;32]{sha256(&self.canonical_bytes())}
}
