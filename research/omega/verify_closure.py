"""Omega successor: actual detached patch/recorder loops and opcode adapters.

Ghost transition parameters specify callback behavior; actual caller
instantiations are separately tracked. No external-body, admit or assumed
application specification is introduced. Exact dependency proof is scoped to
the adapter, not num-bigint's internal arithmetic implementation.
"""
from pathlib import Path
import re
from verify_replay_adapters import split_function, replace_once, emit, qualify
import verify_production as arithmetic

ROOT = Path(__file__).resolve().parents[2]
STORE = "crates/janus-store/src/lib.rs"
VM = "crates/janus-vm/src/lib.rs"
EXACT = "crates/janus-exact/src/lib.rs"

PATCH_SPECS = """
spec fn patch_prefix<S,T,E>(
    entry:S,effects:Seq<T>,transition:spec_fn(S,T)->Result<S,E>,
) -> Result<S,E>
    decreases effects.len(),
{
    if effects.len()==0 { Ok(entry) }
    else {
        match patch_prefix(entry,effects.drop_last(),transition) {
            Err(error) => Err(error),
            Ok(state) => transition(state,effects.last()),
        }
    }
}

proof fn patch_failure_sticky<S,T,E>(
    entry:S,effects:Seq<T>,transition:spec_fn(S,T)->Result<S,E>,n:int,error:E,
)
    requires 0<=n<=effects.len(),patch_prefix(entry,effects.take(n),transition)==Err(error),
    ensures patch_prefix(entry,effects,transition)==Err(error),
    decreases effects.len(),
{
    if n==effects.len() {
        assert(effects.take(n) =~= effects);
    } else {
        let prior=effects.drop_last();
        assert(prior.take(n) =~= effects.take(n));
        patch_failure_sticky(entry,prior,transition,n,error);
    }
}
"""

def verify_patch(args,out,manifest,save):
    source=(ROOT / STORE).read_text()
    for token in ("patch_effects(\n            (self.clone(), size_of::<Self>()),",
                  "patch_effects((next, bytes), emitted,", "&mut next.meta.status,",
                  "(meta.pc, meta.step, meta.fuel, meta.status)"):
        if source.count(token)!=1:
            raise ValueError(f"whole patch caller drift: {token}")
    sig,body=split_function(source,"patch_effects")
    # The return type also appears in the Fn bound; rename only the
    # executable function result, not the callback's return type.
    sig=replace_once(sig,") -> Result<S, E>\nwhere",") -> (out: Result<S, E>)\nwhere")
    sig=replace_once(sig,"apply: F)","apply: F, Ghost(transition): Ghost<spec_fn(S,T)->Result<S,E>>)")
    body=replace_once(body,"    while index < effects.len() {","""
    while index < effects.len()
        invariant index<=effects.len(),
            forall |s:S,t:&T| #[trigger] apply.requires((s,t)),
            forall |s:S,t:&T,r:Result<S,E>|
                #[trigger] apply.ensures((s,t),r) ==> r==transition(s,*t),
            patch_prefix(entry,effects@.take(index as int),transition)==Ok(state),
        decreases effects.len()-index,
    {""")
    body=replace_once(body,"        state = apply(state, &effects[index])?;","""
        let ghost prior=state;
        let ghost extended=effects@.take(index as int+1);
        proof {
            assert(extended.drop_last() =~= effects@.take(index as int));
            assert(extended.last()==effects@[index as int]);
            reveal_with_fuel(patch_prefix,2);
        }
        state=match apply(state, &effects[index]) {
            Ok(next) => next,
            Err(error) => {
                proof {
                    assert(transition(prior,effects@[index as int])==Err(error));
                    assert(patch_prefix(entry,extended,transition)==Err(error));
                    patch_failure_sticky(entry,effects@,transition,index as int+1,error);
                }
                return Err(error);
            },
        };
        proof {
            assert(transition(prior,effects@[index as int])==Ok(state));
            assert(patch_prefix(entry,extended,transition)==Ok(state));
        }""")
    body=replace_once(body,"    Ok(state)","""
    proof { assert(effects@.take(effects@.len() as int) =~= effects@); }
    Ok(state)""")
    fold=emit(sig,body,"""
    requires forall |s:S,t:&T| #[trigger] apply.requires((s,t)),
        forall |s:S,t:&T,r:Result<S,E>|
            #[trigger] apply.ensures((s,t),r) ==> r==transition(s,*t),
    ensures out==patch_prefix(entry,effects@,transition),
""")
    sig,body=split_function(source,"patch_metadata")
    meta=emit(sig,body,"""
    ensures *final(pc)==next.0,*final(step)==next.1,
        *final(fuel)==next.2,*final(status)==next.3,
""")
    generated="use vstd::prelude::*;\nverus! {\n"+PATCH_SPECS+fold+meta+heap_decision(source)+other_writes(source)+"\n}\n"
    qualify(args,out,manifest,save,"whole-patch-fold",generated,
            ["patch_effects","patch_metadata"],7,
            {"patch_effects":("        index += 1;","        index += 2;"),
             "patch_metadata":("*fuel = next.2;","*fuel = 0;")})

def verify_routing(args,out,manifest,save,group,crate):
    source=(ROOT / f"crates/{crate}/src/lib.rs").read_text()
    expected_heap=1 if crate=="janus-ref" else 2
    if source.count("heap_value(")!=expected_heap or source.count("match tape_selection(")!=1:
        raise ValueError("concrete instruction caller drift")
    sig,body=split_function(source,"heap_value")
    sig=sig.replace(" -> T"," -> (out: T)")
    body=replace_once(body,"        None => default.clone(),","""
        None => {
            let copied=default.clone();
            proof {
                assert(vstd::pervasive::cloned(*default,copied));
                assert(copied==*default);
            }
            copied
        },""")
    heap=emit(sig,body,"""
    requires obeys_clone_eq::<T>(),
    ensures out==match cell { Some(value)=>value,None=>*default },
""")
    sig,body=split_function(source,"tape_selection")
    sig=sig.replace(" -> Result<(), Fault>"," -> (out: Result<(), Fault>)")
    body="    proof { reveal(obeys_concrete_eq); }\n"+body
    tape=emit(sig,body,"""
    requires obeys_concrete_eq::<T>(),
    ensures out==match observed {
        None=>Err(Fault::TapeExhausted),
        Some((channel,ty))=>if channel==expected.0 && ty==expected.1 {
            Ok(())
        } else { Err(Fault::TapeMismatch) },
    },
""")
    generated=("use vstd::prelude::*;\nuse vstd::laws_eq::obeys_concrete_eq;\n"
               "use vstd::pervasive::obeys_clone_eq;\nverus! {\n"
               "pub enum Fault { Overflow, DivideByZero, InvalidShift, Address, TapeExhausted, TapeMismatch }\n"
               +heap+tape+"\n}\n")
    qualify(args,out,manifest,save,group,generated,["heap_value","tape_selection"],0,
            {"heap_value":("        Some(value) => value,","        Some(_) => default.clone(),"),
             "tape_selection":("channel == expected.0 && ty == expected.1",
                               "channel == expected.0 || ty == expected.1")})

def verify_bigint(args,out,manifest,save):
    source=(ROOT / EXACT).read_text()
    verify_rational_translation(source, (ROOT / "formal/Janus.lean").read_text())
    for module, path in (("janus-ref","Reference"), ("janus-vm","Reduced")):
        engine = (ROOT / f"crates/{module}/src/lib.rs").read_text()
        if engine.count(f"a.binary(&b, exact_op(op), exact::Path::{path}, EXACT_LIMITS)") != 1:
            raise ValueError(f"rational call drift: {module}")
    lock=(ROOT / "Cargo.lock").read_text()
    if 'name = "num-bigint"\nversion = "0.4.6"' not in lock:
        raise ValueError("bigint dependency version drift")
    for token in ("bigint_work_shape(a.bits(), b.bits(), op)",
                  "magnitude_bits(n as u32, first) > limits.max_bits"):
        if source.count(token)!=1:
            raise ValueError(f"exact adapter caller drift: {token}")
    for crate in ("janus-ref","janus-vm"):
        engine=(ROOT / f"crates/{crate}/src/lib.rs").read_text()
        if engine.count("exact_result(a.binary(&b, exact_op(op), EXACT_LIMITS), Value::Bigint)")!=1:
            raise ValueError("shared bigint operation caller drift")
    sig,body=split_function(source,"bigint_work_shape")
    sig=sig.replace(" -> (u64, u64)"," -> (out: (u64, u64))")
    work=emit(sig,body,"""
    ensures out==match op {
        Op::Add | Op::Sub => (if a>=b {a} else {b},1),
        _ => (a,b),
    },
""")
    sig,body=split_function(source,"magnitude_bits")
    sig=sig.replace(" -> u64"," -> (out: u64)")
    width=emit(sig,body,"""
    ensures out as int==if length==0 || first==0 {0}
        else {8*(length as int-1)+top_width(first)},
        length>0 && first>0 ==> 8*(length as int-1)<out as int<=8*length as int,
""")
    generated=("use vstd::prelude::*;\nverus! {\n"
               "pub enum Op { Add, Sub, Mul, Div, Rem }\n"
               """spec fn top_width(first:u8)->int {
    if first>=128 {8} else if first>=64 {7} else if first>=32 {6}
    else if first>=16 {5} else if first>=8 {4} else if first>=4 {3}
    else if first>=2 {2} else {1}
}
"""+work+width+"\n}\n")
    qualify(args,out,manifest,save,"bigint-boundary",generated,
            ["bigint_work_shape","magnitude_bits"],0,
            {"bigint_work_shape":("(if a >= b { a } else { b }, 1)","(a, 1)"),
             "magnitude_bits":("* 8 + top","* 8 + 0")})

RECORD_SPECS = """
spec fn record_model<S,T,E>(
    entry:S,n:nat,running:spec_fn(S)->bool,advance:spec_fn(S)->Result<(S,T),E>,
) -> Result<(S,Seq<T>),E>
    decreases n,
{
    if n==0 { Ok((entry,Seq::empty())) }
    else {
        match record_model(entry,(n-1) as nat,running,advance) {
            Err(error)=>Err(error),
            Ok((state,trace))=>
                if !running(state) { Ok((state,trace)) }
                else {
                    match advance(state) {
                        Err(error)=>Err(error),
                        Ok((next,t))=>Ok((next,trace.push(t))),
                    }
                },
        }
    }
}

spec fn record_finished<S,T,E>(result:Result<(S,Seq<T>),E>,running:spec_fn(S)->bool)->bool {
    match result { Err(_)=>true,Ok((state,_))=>!running(state) }
}

proof fn record_finished_sticky<S,T,E>(
    entry:S,n:nat,cap:nat,running:spec_fn(S)->bool,advance:spec_fn(S)->Result<(S,T),E>,
    result:Result<(S,Seq<T>),E>,
)
    requires n<=cap,record_model(entry,n,running,advance)==result,record_finished(result,running),
    ensures record_model(entry,cap,running,advance)==result,
    decreases cap,
{
    if n<cap {
        record_finished_sticky(entry,n,(cap-1) as nat,running,advance,result);
        reveal_with_fuel(record_model,2);
    }
}
"""

def verify_record(args,out,manifest,save):
    source=(ROOT / VM).read_text()
    if source.count("let (state, templates) = replay_record_walk(")!=1:
        raise ValueError("actual record caller drift")
    sig,body=split_function(source,"replay_record_walk")
    sig=replace_once(sig,"    advance: F,","""    advance: F,
    Ghost(is_running): Ghost<spec_fn(S)->bool>,
    Ghost(transition): Ghost<spec_fn(S)->Result<(S,T),E>>,""")
    sig=replace_once(sig,"-> Result<(S, Vec<T>), E>","-> (out: Result<(S, Vec<T>), E>)")
    body=replace_once(body,"    while templates.len() < cap && running(&state) {","""
    while templates.len() < cap && running(&state)
        invariant templates@.len()<=cap,
            forall |s:&S| #[trigger] running.requires((s,)),
            forall |s:&S,r:bool| #[trigger] running.ensures((s,),r) ==> r==is_running(*s),
            forall |s:&S| #[trigger] advance.requires((s,)),
            forall |s:&S,r:Result<(S,T),E>| #[trigger] advance.ensures((s,),r) ==> r==transition(*s),
            record_model(entry,templates@.len(),is_running,transition)==Ok((state,templates@)),
        decreases cap-templates@.len(),
    {""")
    body=replace_once(body,"        let (next, template) = advance(&state)?;","""
        let ghost prior=templates@;
        let ghost old_state=state;
        proof {
            assert(is_running(old_state));
            reveal_with_fuel(record_model,2);
        }
        let (next, template)=match advance(&state) {
            Ok(pair)=>pair,
            Err(error)=>{
                proof {
                    assert(transition(old_state)==Err(error));
                    assert(record_model(entry,prior.len()+1,is_running,transition)==Err(error));
                    record_finished_sticky(entry,prior.len()+1,cap as nat,is_running,transition,Err(error));
                }
                return Err(error);
            },
        };""")
    body=replace_once(body,"        state = next;","""
        state = next;
        proof {
            assert(transition(old_state)==Ok((next,template)));
            assert(templates@.len()==prior.len()+1);
            assert(record_model(entry,templates@.len(),is_running,transition)==Ok((state,templates@)));
        }""")
    body=replace_once(body,"    Ok((state, templates))","""
    proof {
        if templates@.len()<cap {
            assert(!is_running(state));
            record_finished_sticky(entry,templates@.len(),cap as nat,is_running,transition,
                Ok((state,templates@)));
        }
    }
    Ok((state, templates))""")
    walk=emit(sig,body,"""
    requires forall |s:&S| #[trigger] running.requires((s,)),
        forall |s:&S,r:bool| #[trigger] running.ensures((s,),r) ==> r==is_running(*s),
        forall |s:&S| #[trigger] advance.requires((s,)),
        forall |s:&S,r:Result<(S,T),E>| #[trigger] advance.ensures((s,),r) ==> r==transition(*s),
    ensures match out {
        Ok((state,trace))=>trace@.len()<=cap
            && record_model(entry,cap as nat,is_running,transition)==Ok((state,trace@)),
        Err(error)=>record_model(entry,cap as nat,is_running,transition)==Err(error),
    },
""")
    generated="use vstd::prelude::*;\nverus! {\n"+RECORD_SPECS+walk+advance_result(source)+"\n}\n"
    # Include the source-anchored callback result lemma in the inventory.
    qualify(args,out,manifest,save,"recorder-walk",generated,["replay_record_walk"],4,
            {"replay_record_walk":("templates.push(template);","let _ = template;")})

# Auxiliary lemmas over observations. Keep these out of the production
# body count. The translation checks the exact source fragment before
# lowering method calls to observations and ? to explicit early returns.
def heap_decision(source):
    start = "                    Location::Heap(i) => {"
    callback = source.split("|(mut next, mut bytes), (loc, v)| {")
    if len(callback) != 2:
        raise ValueError("write callback drift")
    fragment = callback[1].split("                    Location::Cursor =>")[0]
    expected = """                    Location::Heap(i) => {
                        if i >= heap_capacity || v.ty() != heap_default.ty() {
                            return Err(StoreError::Shape);
                        }
                        let old = next.heap_cell(i).map_or(0, |x| x.dynamic_bytes());
                        let value = (v != &heap_default).then(|| v.clone());
                        bytes += next
                            .heap
                            .patch_cell(&mut next.dynamic_bytes, i, value, old)?;
                    }
"""
    if fragment.count(start) != 1 or not fragment.endswith(expected):
        raise ValueError("heap write decision drift")
    guard = expected.split("if ", 1)[1].split(" {", 1)[0]
    guard = replace_once(guard, "v.ty() != heap_default.ty()", "!same_type")
    return emit("fn heap_decision(i:u64, heap_capacity:u64, same_type:bool, "
                "is_default:bool, previous:Option<usize>) -> (out:Option<(bool,usize)>)",
                """    if """ + guard + """ { return None; }
    let old = match previous { None => 0, Some(n) => n };
    Some((!is_default, old))""", """
    ensures match out {
        None => i >= heap_capacity || !same_type,
        Some((present,old)) => i < heap_capacity && same_type
            && present == !is_default
            && old == match previous { None => 0, Some(n) => n },
    },
""")


def advance_result(source):
    expected = """            |state| state.status() == Status::Running,
            |state| {
                let t = self.evaluate(state)?;
                let next = self.apply(state, &t)?.0;
                Ok::<_, Error>((next, t))
            },"""
    if source.count(expected) != 1:
        raise ValueError("record advance callback drift")
    # Keep shared leaf operations aligned across the two interpreters.
    # Rational reduction and ordering have different implementations.
    ref = (ROOT / "crates/janus-ref/src/lib.rs").read_text()
    for name in ("unary", "exact_op", "exact_error", "exact_result", "heap_value",
                 "tape_selection", "checked_address", "assertion_status", "select_operand"):
        pattern = rf"(?ms)^fn {name}(?:<|\().*?^\}}"
        left, right = (re.findall(pattern, code) for code in (ref, source))
        if len(left) != 1 or left != right:
            raise ValueError(f"interpreter leaf divergence: {name}")
    # Specialize the receiver to its two methods. Both methods get the
    # same root, and application gets the exact template just evaluated.
    step = """    pub fn step(&self, r: &Root) -> Result<(Root, Event), Error> {
        let t = self.evaluate(r)?;
        self.apply(r, &t)
    }"""
    if source.count(step) != 1:
        raise ValueError("VM step sequencing drift")
    body = source.split(expected.splitlines()[0] + "\n            |state| {\n")[1]
    body = body.split("\n            },", 1)[0]
    body = replace_once(body, "self.evaluate(state)?",
        "match evaluate(state) { Ok(t) => t, Err(e) => return Err(e) }")
    body = replace_once(body, "self.apply(state, &t)?.0",
        "match apply(state, &t) { Ok(pair) => pair.0, Err(e) => return Err(e) }")
    body = replace_once(body, "Ok::<_, Error>", "Ok::<_, E>")
    return emit("""fn advance_result<S,T,E,A,F,G>(
        state:&S, evaluate:F, apply:G,
        Ghost(eval):Ghost<spec_fn(S)->Result<T,E>>,
        Ghost(commit):Ghost<spec_fn(S,T)->Result<(S,A),E>>,
    ) -> (out:Result<(S,T),E>)
    where F:Fn(&S)->Result<T,E>, G:Fn(&S,&T)->Result<(S,A),E>""", body, """
    requires
        evaluate.requires((state,)),
        forall |r:Result<T,E>| #[trigger] evaluate.ensures((state,),r) ==> r==eval(*state),
        forall |t:&T| #[trigger] apply.requires((state,t)),
        forall |t:&T,r:Result<(S,A),E>| #[trigger] apply.ensures((state,t),r)
            ==> r==commit(*state,*t),
    ensures out == match eval(*state) {
        Err(e) => Err(e),
        Ok(t) => match commit(*state,t) {
            Err(e) => Err(e),
            Ok(pair) => Ok((pair.0,t)),
        },
    },
""")

def other_writes(source):
    # Observations at the trie call boundary. An absent register and a
    # non-word cursor both map to Shape. The output capacity guard is
    # established by patch_output_fits before either fold.
    register = """|(mut next, mut bytes), (loc, v)| {
                let loc = *loc;
                if !v.within_guest_limits() {
                    return Err(StoreError::Limit);
                }
                match loc {
                    Location::Register(i) => {
                        let old = next.register(i).ok_or(StoreError::Shape)?;
                        if old.ty() != v.ty() {
                            return Err(StoreError::Shape);
                        }
                        bytes += next.registers.patch_dense_cell(
                            &mut next.dynamic_bytes,
                            next.register_len,
                            i,
                            v.clone(),
                            old.dynamic_bytes(),
                        )?;
                    }
"""
    cursor = """                    Location::Cursor => {
                        let Value::U64(c) = v else {
                            return Err(StoreError::Shape);
                        };
                        next.meta.cursor = *c;
                    }
                }
"""
    output = """emitted, |(mut next, mut bytes), item| {
                if !item.value.within_guest_limits() {
                    return Err(StoreError::Limit);
                }
                bytes += next.output.patch_dense_cell(
                    &mut next.dynamic_bytes,
                    next.output_len,
                    next.output_len,
                    item.clone(),
                    0,
                )?;
                next.output_len += 1;
"""
    for fragment in (register, cursor, output):
        if source.count(fragment) != 1:
            raise ValueError("store callback drift")
    return emit("fn register_decision(fits:bool, prior:Option<(u32,usize)>, ty:u32) "
                "-> (out:Result<usize,bool>)", """
    if !fits { return Err(true); }
    let old = match prior { Some(v) => v, None => return Err(false) };
    if old.0 != ty { return Err(false); }
    Ok(old.1)""", """
    ensures out == if !fits { Err(true) } else { match prior {
        Some(v) => if v.0==ty { Ok(v.1) } else { Err(false) },
        None => Err(false),
    } },
""") + emit("fn cursor_decision(fits:bool, word:Option<u64>) -> (out:Result<u64,bool>)", """
    if !fits { return Err(true); }
    let c = match word { Some(c) => c, None => return Err(false) };
    Ok(c)""", """
    ensures out == if !fits { Err(true) } else { match word {
        Some(c) => Ok(c), None => Err(false),
    } },
""") + emit("fn append_decision(fits:bool, len:u32, succeeded:bool) "
            "-> (out:Option<(u32,u32)>)", """
    if !fits { return None; }
    let index = len;
    if !succeeded { return None; }
    Some((index,len+1))""", """
    requires len < u32::MAX,
    ensures match out {
        None => !fits || !succeeded,
        Some(pair) => fits && succeeded && pair.0==len && pair.1 as int==len as int+1,
    },
""")


def verify_rational_translation(source, lean):
    """Fail closed on changes outside the small supported expression grammar.

    Match control flow, checked budgets and sign handling literally. Translate
    the Rust arithmetic RHSs into the definitions checked by Lean. The bridge
    uses integer multiplication and exact gcd divisions, not an implementation
    proof of num-bigint. No arbitrary Rust expressions are evaluated.
    """
    import hashlib
    def section(text, start, end):
        if text.count(start) != 1:
            raise ValueError(f"rational source inventory: {start}")
        return text.split(start,1)[1].split(end,1)[0]

    def pin(fragment, digest):
        if hashlib.sha256(fragment.encode()).hexdigest() != digest:
            raise ValueError("unreviewed rational control flow or normalization")

    binary = section(source, "pub fn binary(&self, rhs: &Self, op: Op, path:", "\n    }")
    normalize = section(source, "fn normalize(", "\n    }")
    pin(normalize, "a904e35b42af6c94cd2d38607c420a837415d6a2c5a09f81655be64841330ff1")
    pattern = r"(?m)^            \(Path::Reference, Op::(Add|Sub|Mul|Div)\) => (\([a-d *+,-]+\)),"
    arms = re.findall(pattern,binary)
    if [op for op,_ in arms] != ["Add","Sub","Mul","Div"]:
        raise ValueError("incomplete reference arithmetic")
    shape = re.sub(pattern,r"direct \1",binary)
    expressions = re.findall(r"(?m)^                    ([a-d *&+-]+)$",shape)
    if len(expressions) != 2:
        raise ValueError("incomplete reduced add/sub")
    shape = re.sub(r"(?m)^                    ([a-d *&+-]+)$","numerator",shape)
    cross = re.findall(r"(?m)^                (\(\([a-h /*&(),]+\))$",shape)
    if len(cross) != 1:
        raise ValueError("incomplete reduced product")
    shape = shape.replace(cross[0],"product")
    pin(shape, "be2b49686c597e7fe7d6ea8d7cd9c8689bf63901fbed3930b5599b3adb1ccc28")

    def compact(t):
        return "".join(t.split())
    def translated(t):
        return compact(t.replace("&dd","(d/g)").replace("&bd","(b/g)")
                       .replace("&g","g").replace("&h","h"))
    expected = " : Op) (a b c d : Int) : Pair := match op with "
    for op,expr in arms:
        expected += "| ." + op.lower() + " => " + translated(expr)
    expected += """| .rem => (0,0)
def cross (a b c d : Int) : Pair :=
  let g : Int := Int.gcd a d
  let h : Int := Int.gcd c b
  """ + translated(cross[0]) + """
def reduced (op : Op) (a b c d : Int) : Pair :=
  let g : Int := Int.gcd b d
  match op with
  | .add => (""" + translated(expressions[0]) + """,(b/g)*d)
  | .sub => (""" + translated(expressions[1]) + """,(b/g)*d)
  | .mul => cross a b c d
  | .div => cross a b d c
  | .rem => (0,0)
"""
    if compact(section(lean,"def direct (op","theorem gcd_pos")) != compact(expected):
        raise ValueError("Rust rational operations differ from Lean")
