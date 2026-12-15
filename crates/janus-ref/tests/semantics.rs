use janus_ir::{Heap,Channel,Instr,Program,Ty,Value,VerifiedProgram,VERSION};
use janus_ref::{Machine,Item,Status,Fault,Location};
use std::collections::BTreeMap;
use Instr::*;
use Ty::*;
fn machine(registers:Vec<Ty>, instructions:Vec<Instr>, tape:Vec<Item>)->Machine {
    Machine::new(VerifiedProgram::verify(Program{format:VERSION.into(),registers,heap:Heap{ty:I64,capacity:8,default:Value::I64(0)},channels:vec![Channel{name:"x".into(),ty:I64}],instructions}).unwrap(),tape).unwrap()
}
fn binary(op:Instr,a:Value,b:Value)->(Value,Status) {
    let m=machine(vec![a.ty(),a.ty(),a.ty()],vec![op,Halt{}],vec![]);
    let s=m.initial(Some(vec![a,b,a.ty().zero()]),BTreeMap::new(),2).unwrap();
    let (n,_)=m.step(&s).unwrap();
    (n.registers[2],n.status)
}
#[test]
fn signed_arithmetic_oracle(){
    let ops=[Add{dst:2,lhs:0,rhs:1},Sub{dst:2,lhs:0,rhs:1},Mul{dst:2,lhs:0,rhs:1},Div{dst:2,lhs:0,rhs:1},Rem{dst:2,lhs:0,rhs:1}];
    let vals=[i64::MIN,-100,-7,-1,0,1,3,100,i64::MAX];
    for a in vals {for b in vals {for (k,op) in ops.iter().enumerate(){
        let (actual,status)=binary(*op,Value::I64(a),Value::I64(b));
        let expected=if k>=3&&b==0{Err(Fault::DivideByZero)}else if k>=3&&a==i64::MIN&&b== -1{Err(Fault::Overflow)}else{
            let (a,b)=(i128::from(a),i128::from(b));
            let x=match k{0=>a+b,1=>a-b,2=>a*b,3=>a/b,_=>a%b};
            i64::try_from(x).map_err(|_|Fault::Overflow)
        };
        match expected{Ok(x)=>assert_eq!((actual,status),(Value::I64(x),Status::Running)),Err(f)=>assert_eq!((actual,status),(Value::I64(0),Status::Fault(f)))}
    }}}
}
#[test]
fn unsigned_arithmetic_oracle(){
    let ops=[Add{dst:2,lhs:0,rhs:1},Sub{dst:2,lhs:0,rhs:1},Mul{dst:2,lhs:0,rhs:1},Div{dst:2,lhs:0,rhs:1},Rem{dst:2,lhs:0,rhs:1}];
    let vals=[0_u64,1,2,63,64,1<<63,u64::MAX];
    for a in vals {for b in vals {for (k,op) in ops.iter().enumerate(){
        let (actual,status)=binary(*op,Value::U64(a),Value::U64(b));
        let expected=if k>=3&&b==0{Err(Fault::DivideByZero)}else if k==1&&a<b{Err(Fault::Overflow)}else{
            let (a,b)=(u128::from(a),u128::from(b));
            let x=match k{0=>a+b,1=>a-b,2=>a*b,3=>a/b,_=>a%b};
            u64::try_from(x).map_err(|_|Fault::Overflow)
        };
        match expected{Ok(x)=>assert_eq!((actual,status),(Value::U64(x),Status::Running)),Err(f)=>assert_eq!((actual,status),(Value::U64(0),Status::Fault(f)))}
    }}}
}
#[test]
fn assertion_and_fuel(){
    let m=machine(vec![I64,I64,Bool],vec![Const{dst:0,value:Value::I64(10)},Const{dst:1,value:Value::I64(2)},Lt{dst:2,lhs:0,rhs:1},Assert{cond:2},Halt{}],vec![]);
    let s=m.initial(None,BTreeMap::new(),10).unwrap();
    let t=m.run(s).unwrap();
    let end=t.states.last().unwrap();
    assert_eq!((end.status,end.step,end.pc,end.fuel),(Status::AssertFailed,4,3,6));
    let mut branch=t.states[2].clone();branch.registers[1]=Value::I64(11);
    let alternative=m.run(branch).unwrap();
    assert_eq!((alternative.states.last().unwrap().status,alternative.states.last().unwrap().step),(Status::Halted,5));
    assert_eq!(t.states[2].registers[1],Value::I64(2));
    let zero=m.initial(None,BTreeMap::new(),0).unwrap();
    assert_eq!(m.run(zero).unwrap().events.len(),0);
    let t=m.run(m.initial(None,BTreeMap::new(),1).unwrap()).unwrap();
    assert_eq!((t.states[1].status,t.states[1].pc,t.states[1].registers[0]),(Status::FuelExhausted,1,Value::I64(10)));
}
#[test]
fn write_only_and_dynamic_address(){
    let m=machine(vec![U64,I64,I64],vec![Const{dst:1,value:Value::I64(7)},Store{index:0,src:1},Load{dst:2,index:0},Halt{}],vec![]);
    let t=m.run(m.initial(Some(vec![Value::U64(3),Value::I64(7),Value::I64(0)]),BTreeMap::new(),4).unwrap()).unwrap();
    assert_eq!(t.events[0].reads,vec![]);
    assert_eq!(t.events[0].writes,vec![(Location::Register(1),Value::I64(7))]);
    assert_eq!(t.events[2].reads,vec![(Location::Register(0),Value::U64(3)),(Location::Heap(3),Value::I64(7))]);
    assert_eq!(t.states[4].registers[2],Value::I64(7));
    assert_eq!(t.states[4].status,Status::Halted);
    let s=m.initial(Some(vec![Value::U64(u64::MAX),Value::I64(0),Value::I64(0)]),BTreeMap::new(),2).unwrap();
    let t=m.run(s).unwrap();
    assert_eq!(t.states[2].status,Status::Fault(Fault::Address));
    assert_eq!(t.states[2].heap,t.states[1].heap);
    assert_eq!(t.states[2].pc,1);
    assert!(t.events[1].writes.is_empty());
}
#[test]
fn tape_output_and_fault_atomicity(){
    let m=machine(vec![I64],vec![Read{dst:0,channel:0},Emit{channel:0,src:0},Read{dst:0,channel:0},Halt{}],vec![Item{channel:0,value:Value::I64(5)},Item{channel:0,value:Value::Bool(true)}]);
    let t=m.run(m.initial(None,BTreeMap::new(),3).unwrap()).unwrap();
    assert_eq!(t.states[3].status,Status::Fault(Fault::TapeMismatch));
    assert_eq!(t.states[3].cursor,1);
    assert_eq!(t.states[3].output,vec![Item{channel:0,value:Value::I64(5)}]);
    assert_eq!(t.states[3].registers,vec![Value::I64(5)]);
    assert_eq!(t.events[2].reads,vec![(Location::Cursor,Value::U64(1))]);
    assert!(t.events[2].writes.is_empty());
}
#[test]
fn control_select_shift_and_boolean(){
    let m=machine(vec![I64,U64,Bool,I64],vec![
        Shr{dst:3,value:0,count:1},Neg{dst:0,src:0},Not{dst:2,src:2},
        Select{dst:3,cond:2,yes:0,no:3},Br{cond:2,yes:6,no:5},
        Jmp{target:7},Xor{dst:3,lhs:0,rhs:3},Halt{}
    ],vec![]);
    let t=m.run(m.initial(Some(vec![Value::I64(-8),Value::U64(2),Value::Bool(false),Value::I64(0)]),BTreeMap::new(),8).unwrap()).unwrap();
    assert_eq!(t.states[1].registers[3],Value::I64(-2));
    assert_eq!(t.states[4].registers[3],Value::I64(8));
    assert_eq!(t.states.last().unwrap().registers[3],Value::I64(0));
    assert_eq!(t.events.iter().map(|e|e.pc).collect::<Vec<_>>(),vec![0,1,2,3,4,6,7]);
}
