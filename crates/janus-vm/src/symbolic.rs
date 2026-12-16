//! Optional untrusted symbolic accelerator. No solver result proves infeasibility.
use crate::inverse::{self, Choice, Cmp, Expr, Outcome, Problem, Witness};
use janus_ir::{Instr, Ty, Value, VERSION};
use janus_ref::{Fault, Location, Status};
use std::fmt::Write;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error { Unsupported, Limit, InvalidCandidate }

#[derive(Clone, Copy, Debug)]
pub struct Limits { pub max_fuel: u64, pub max_bytes: usize }
impl Default for Limits {
    fn default() -> Self { Self { max_fuel: 128, max_bytes: 16 * 1024 * 1024 } }
}
fn bv(v: u64) -> String { format!("(_ bv{v} 64)") }
fn val(v: &Value) -> Result<String, Error> {
    Ok(bv(match v { Value::Bool(x) => u64::from(*x), Value::I64(x) => *x as u64, Value::U64(x) => *x, _ => return Err(Error::Unsupported) }))
}
fn status(s: Status) -> u8 {
    match s {
        Status::Running => 0, Status::Halted => 1, Status::AssertFailed => 2, Status::FuelExhausted => 3,
        Status::Fault(Fault::Overflow) => 4, Status::Fault(Fault::DivideByZero) => 5,
        Status::Fault(Fault::InvalidShift) => 6, Status::Fault(Fault::Address) => 7,
        Status::Fault(Fault::TapeExhausted) => 8, Status::Fault(Fault::TapeMismatch) => 9,
    }
}
fn ite(c: &str, a: &str, b: &str) -> String { format!("(ite {c} {a} {b})") }
fn eq(a: &str, b: &str) -> String { format!("(= {a} {b})") }
fn cmp(c: Cmp, a: &str, b: &str, ty: Option<Ty>) -> String {
    if c == Cmp::Eq { return eq(a,b); }
    if c == Cmp::Ne { return format!("(not (= {a} {b}))"); }
    let op = match (c, ty) {
        (Cmp::Lt,None)=>"<", (Cmp::Le,None)=>"<=", (Cmp::Gt,None)=>">", (Cmp::Ge,None)=>">=",
        (Cmp::Lt,Some(Ty::I64))=>"bvslt", (Cmp::Le,Some(Ty::I64))=>"bvsle",
        (Cmp::Gt,Some(Ty::I64))=>"bvsgt", (Cmp::Ge,Some(Ty::I64))=>"bvsge",
        (Cmp::Lt,_)=>"bvult", (Cmp::Le,_)=>"bvule", (Cmp::Gt,_)=>"bvugt", (Cmp::Ge,_)=>"bvuge",
        _=>unreachable!(),
    };
    format!("({op} {a} {b})")
}
fn define(s: &mut String, name: &str, sort: &str, expr: &str) {
    writeln!(s,"(declare-const {name} {sort})\n(assert (= {name} {expr}))").unwrap();
}
const BV: &str = "(_ BitVec 64)";
/// Exact bounded unrolling for the supported register-only v1 subset.
/// Unsupported memory/tape/output instructions fail closed, never become unconstrained.
pub fn encode(p: &Problem, limits: Limits, upper: Option<inverse::Key>) -> Result<String, Error> {
    let code = p.program().program();
    let root = p.root();
    if code.format != VERSION || code.registers.iter().any(|t| t.is_exact())
        || code.instructions.iter().any(|i| matches!(i,Instr::Load{..}|Instr::Store{..}|Instr::Read{..}|Instr::Emit{..}))
        || p.manifest().domains.iter().any(|d| !matches!(d.target,Location::Register(_))) {
        return Err(Error::Unsupported);
    }
    if root.fuel > limits.max_fuel.min(256) || code.instructions.len()>256 || code.registers.len()>128
        || p.manifest().domains.len()>128 || p.manifest().domains.iter().any(|d| d.choices.len()>32) || root.step.checked_add(root.fuel).is_none() || limits.max_bytes>64*1024*1024 {
        return Err(Error::Limit);
    }
    let mut s=String::from("(set-logic ALL)\n");
    let mut costs=vec!["0".to_string(),"0".to_string()];
    let mut rank="0".to_string();
    for (i,d) in p.manifest().domains.iter().enumerate() {
        let c=format!("c{i}");
        writeln!(s,"(declare-const {c} Int)\n(assert (and (<= 0 {c}) (< {c} {})))",d.choices.len()).unwrap();
        let mut cost="0".to_string();
        for (j,ch) in d.choices.iter().enumerate().skip(1) { cost=ite(&eq(&c,&j.to_string()),&ch.cost().to_string(),&cost); }
        costs.push(cost);
        rank=format!("(+ (* {rank} {}) {c})",d.choices.len());
        // A selected edit is required to occur on a running boundary; no-change is exempt.
        if d.step-root.step >= root.fuel { writeln!(s,"(assert (= {c} 0))").unwrap(); }
    }
    define(&mut s,"cost","Int",&format!("(+ {})",costs.join(" ")));
    define(&mut s,"rank","Int",&rank);
    if let Some(k)=upper { writeln!(s,"(assert (or (< cost {}) (and (= cost {}) (< rank {}))))",k.cost,k.cost,k.rank).unwrap(); }
    define(&mut s,"pc0","Int",&root.pc.to_string());
    define(&mut s,"st0","Int",&status(root.status).to_string());
    define(&mut s,"n0","Int","0");
    for (r,v) in root.registers.iter().enumerate() { define(&mut s,&format!("r0_{r}"),BV,&val(v)?); }
    for t in 0..root.fuel {
        let running=eq(&format!("st{t}"),"0");
        for (r,_) in code.registers.iter().enumerate() {
            let mut value=format!("r{t}_{r}");
            for (i,d) in p.manifest().domains.iter().enumerate() {
                if d.step==root.step+t && d.target==Location::Register(r as u32) {
                    writeln!(s,"(assert (or (= c{i} 0) {running}))").unwrap();
                    for (j,ch) in d.choices.iter().enumerate().skip(1) {
                        if let Choice::Set{value:v,..}=ch { value=ite(&eq(&format!("c{i}"),&j.to_string()),&val(v)?,&value); }
                    }
                }
            }
            define(&mut s,&format!("e{t}_{r}"),BV,&value);
        }
        let read=|r:u32|format!("e{t}_{r}");
        let mut pc=format!("pc{t}");
        let mut st=format!("st{t}");
        let mut regs:Vec<_>=(0..code.registers.len()).map(|r|format!("e{t}_{r}")).collect();
        for (i,instr) in code.instructions.iter().enumerate() {
            use Instr::*;
            let active=format!("(and {running} (= pc{t} {i}))");
            let mut next=(i+1).to_string();
            let mut fault="0".to_string();
            let mut write=None;
            match instr {
                Nop{}=>{},
                Const{dst,value}=>write=Some((*dst,val(value)?)),
                Mov{dst,src}=>write=Some((*dst,read(*src))),
                Add{dst,lhs,rhs}|Sub{dst,lhs,rhs}|Mul{dst,lhs,rhs}=>{
                    let a=read(*lhs); let b=read(*rhs);
                    let op=match instr {Add{..}=>"bvadd",Sub{..}=>"bvsub",_=>"bvmul"};
                    let ext=if code.registers[*dst as usize]==Ty::I64 {"sign_extend"} else {"zero_extend"};
                    let v=format!("({op} {a} {b})");
                    let wide=format!("({op} ((_ {ext} 64) {a}) ((_ {ext} 64) {b}))");
                    fault=ite(&eq(&wide,&format!("((_ {ext} 64) {v})")),"0","4");
                    write=Some((*dst,v));
                }
                Div{dst,lhs,rhs}|Rem{dst,lhs,rhs}=>{
                    let a=read(*lhs);let b=read(*rhs);
                    let signed=code.registers[*dst as usize]==Ty::I64;
                    let op=match (signed,instr){(true,Div{..})=>"bvsdiv",(true,_)=>"bvsrem",(false,Div{..})=>"bvudiv",_=>"bvurem"};
                    if signed {fault=ite(&format!("(and (= {a} {}) (= {b} {}))",bv(1<<63),bv(u64::MAX)),"4","0");}
                    fault=ite(&eq(&b,&bv(0)),"5",&fault);
                    write=Some((*dst,format!("({op} {a} {b})")));
                }
                Neg{dst,src}=>{let a=read(*src);fault=ite(&eq(&a,&bv(1<<63)),"4","0");write=Some((*dst,format!("(bvneg {a})")));}
                And{dst,lhs,rhs}|Or{dst,lhs,rhs}|Xor{dst,lhs,rhs}=>{
                    let op=match instr{And{..}=>"bvand",Or{..}=>"bvor",_=>"bvxor"};
                    write=Some((*dst,format!("({op} {} {})",read(*lhs),read(*rhs))));
                }
                Not{dst,src}=>{let a=read(*src);write=Some((*dst,if code.registers[*dst as usize]==Ty::Bool{format!("(bvxor {a} {})",bv(1))}else{format!("(bvnot {a})")}));}
                Shl{dst,value,count}|Shr{dst,value,count}=>{
                    let a=read(*value);let b=read(*count);
                    let op=if matches!(instr,Shl{..}){"bvshl"}else if code.registers[*dst as usize]==Ty::I64{"bvashr"}else{"bvlshr"};
                    fault=ite(&format!("(bvult {b} {})",bv(64)),"0","6");
                    write=Some((*dst,format!("({op} {a} {b})")));
                }
                Eq{dst,lhs,rhs}|Ne{dst,lhs,rhs}|Lt{dst,lhs,rhs}|Le{dst,lhs,rhs}|Gt{dst,lhs,rhs}|Ge{dst,lhs,rhs}=>{
                    let c=match instr{Eq{..}=>Cmp::Eq,Ne{..}=>Cmp::Ne,Lt{..}=>Cmp::Lt,Le{..}=>Cmp::Le,Gt{..}=>Cmp::Gt,_=>Cmp::Ge};
                    write=Some((*dst,ite(&cmp(c,&read(*lhs),&read(*rhs),Some(code.registers[*lhs as usize])),&bv(1),&bv(0))));
                }
                Select{dst,cond,yes,no}=>write=Some((*dst,ite(&eq(&read(*cond),&bv(1)),&read(*yes),&read(*no)))),
                Jmp{target}=>next=target.to_string(),
                Br{cond,yes,no}=>next=ite(&eq(&read(*cond),&bv(1)),&yes.to_string(),&no.to_string()),
                Assert{cond}=>fault=ite(&eq(&read(*cond),&bv(1)),"0","2"),
                Halt{}=>fault="1".to_string(),
                _=>return Err(Error::Unsupported),
            }
            // Named terms prevent repeated expression expansion. Every operation reads the pre-step registers.
            let f=format!("f{t}_{i}");define(&mut s,&f,"Int",&fault);
            if let Some((dst,v))=write {
                let r=dst as usize;
                regs[r]=ite(&format!("(and {active} (= {f} 0))"),&v,&regs[r]);
            }
            pc=ite(&format!("(and {active} (= {f} 0))"),&next,&pc);
            let final_status=if t+1==root.fuel {ite(&eq(&f,"0"),"3",&f)}else{f};
            st=ite(&active,&final_status,&st);
        }
        let n=t+1;
        define(&mut s,&format!("pc{n}"),"Int",&pc);
        define(&mut s,&format!("st{n}"),"Int",&st);
        define(&mut s,&format!("n{n}"),"Int",&format!("(+ n{t} (ite {running} 1 0))"));
        for (r,v) in regs.iter().enumerate(){define(&mut s,&format!("r{n}_{r}"),BV,v);}
        if s.len()>limits.max_bytes{return Err(Error::Limit);}
    }
    let t=root.fuel;
    let mut stack:Vec<String>=Vec::new();
    for e in &p.manifest().goal {
        let v=match e {
            Expr::Bool(x)=>x.to_string(),
            Expr::Status(x)=>eq(&format!("st{t}"),&status(*x).to_string()),
            Expr::Step(c,x)=>cmp(*c,&format!("(+ {} n{t})",root.step),&x.to_string(),None),
            Expr::Fuel(c,x)=>cmp(*c,&format!("(- {} n{t})",root.fuel),&x.to_string(),None),
            Expr::Pc(c,x)=>cmp(*c,&format!("pc{t}"),&x.to_string(),None),
            Expr::OutputLen(c,x)=>cmp(*c,&root.output.len().to_string(),&x.to_string(),None),
            Expr::Output{index,item}=> (usize::try_from(*index).ok().and_then(|i|root.output.get(i))==item.as_ref()).to_string(),
            Expr::Cell{location,cmp:c,value}=>{
                let a=match location{Location::Register(r)=>format!("r{t}_{r}"),Location::Cursor=>bv(root.cursor),Location::Heap(r)=>val(root.heap.get(r).unwrap_or(&code.heap.default))?};
                cmp(*c,&a,&val(value)?,Some(value.ty()))
            }
            Expr::Not=>format!("(not {})",stack.pop().ok_or(Error::Unsupported)?),
            Expr::And|Expr::Or=>{let b=stack.pop().ok_or(Error::Unsupported)?;let a=stack.pop().ok_or(Error::Unsupported)?;format!("({} {a} {b})",if matches!(e,Expr::And){"and"}else{"or"})}
        };
        stack.push(v);
    }
    let allowed=p.manifest().allowed_status.iter().map(|x|eq(&format!("st{t}"),&status(*x).to_string())).collect::<Vec<_>>().join(" ");
    writeln!(s,"(assert (or {allowed}))\n(assert {})",stack.pop().ok_or(Error::Unsupported)?).unwrap();
    if s.len()>limits.max_bytes{return Err(Error::Limit);}
    Ok(s)
}
/// Solver-provided choices are never trusted; independently replay and bind the actual key.
pub fn check_candidate(p: &Problem, choices: &[usize], max_steps: u64) -> Result<Option<Witness>, Error> {
    if choices.len()!=p.manifest().domains.len(){return Err(Error::InvalidCandidate);}
    let key=p.bound(choices).map_err(|_|Error::InvalidCandidate)?;
    let e=inverse::evaluate_reference(p,choices,max_steps).map_err(|_|Error::InvalidCandidate)?;
    Ok(match e.outcome{Outcome::Goal{digest}=>Some(Witness{choices:choices.to_vec(),key,digest,reached:e.reached}),_=>None})
}
