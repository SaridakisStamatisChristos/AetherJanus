"""Consolidated Core replay-operation and conditional theorem qualification.

The executable expansion body is extracted from production.  Its generic
transition is related to a deterministic specification by explicit premises;
the Vm::apply closure instantiation is a separate open caller obligation.
No new application axiom, admit, or trusted body is introduced.
"""
import re
from pathlib import Path
import verify_production as arithmetic
from verify_replay_adapters import split_function, replace_once, emit, qualify

ROOT = Path(__file__).resolve().parents[2]
VM = "crates/janus-vm/src/lib.rs"

EXPANSION_SPEC = """
spec fn expand_prefix<S,T,E,X>(
    initial: S, templates: Seq<T>, transition: spec_fn(S,T) -> Result<(S,E),X>,
) -> Result<Seq<(S,E)>,X>
    decreases templates.len(),
{
    if templates.len() == 0 { Ok(Seq::empty()) }
    else {
        match expand_prefix(initial,templates.drop_last(),transition) {
            Err(error) => Err(error),
            Ok(prior) => {
                let state = if prior.len() == 0 { initial } else { prior.last().0 };
                match transition(state,templates.last()) {
                    Err(error) => Err(error),
                    Ok(pair) => Ok(prior.push(pair)),
                }
            },
        }
    }
}
"""


def verify_expansion(args, out, manifest, save):
    source = (ROOT / VM).read_text()
    if source.count("replay_expand_fold(r.clone(), &s.templates, |state, template|") != 1:
        raise ValueError("actual expansion caller drift")
    if source.count("!replay_budget_fits(r.state.dynamic_bytes(), added, 32 * 1024 * 1024)") != 1:
        raise ValueError("actual budget caller drift")
    sig, body = split_function(source,"replay_expand_fold")
    # The ghost transition is a logical input only; erased from execution.
    sig = replace_once(sig, "    apply: F,\n", "    apply: F,\n    Ghost(transition): Ghost<spec_fn(S,T) -> Result<(S,E),X>>,\n")
    sig = replace_once(sig," -> Result<Vec<(S, E)>, X>", " -> (out: Result<Vec<(S, E)>, X>)")
    body = replace_once(body,"    let mut out = Vec::with_capacity(templates.len());","""
    let ghost initial = state_at_entry;
    let mut out = Vec::with_capacity(templates.len());""")
    body = replace_once(body,"    while index < templates.len() {","""
    while index < templates.len()
        invariant index <= templates.len(), out@.len() == index,
            initial == state_at_entry,
            obeys_clone_eq::<S>(),
            forall |s: &S, t: &T| #[trigger] apply.requires((s,t)),
            forall |s: &S, t: &T, result: Result<(S,E),X>|
                #[trigger] apply.ensures((s,t),result) ==> result == transition(*s,*t),
            expand_prefix(initial,templates@.take(index as int),transition) == Ok(out@),
            state == if index == 0 { initial } else { out@.last().0 },
        decreases templates.len() - index,
    {""")
    body = replace_once(body,"        let (next, event) = match apply(&state, &templates[index]) {","""
        let ghost prior = out@;
        let ghost old_state = state;
        let ghost extended = templates@.take(index as int + 1);
        proof {
            assert(extended.drop_last() =~= templates@.take(index as int));
            assert(extended.last() == templates@[index as int]);
            reveal_with_fuel(expand_prefix,2);
        }
        let (next, event) = match apply(&state, &templates[index]) {""")
    body = replace_once(body,"            Err(error) => return Err(error),","""
            Err(error) => {
                proof {
                    assert(transition(old_state,templates@[index as int]) == Err(error));
                    assert(expand_prefix(initial,extended,transition) == Err(error));
                    // A failed prefix cannot become successful by extending it.
                    expansion_failure_sticky(initial,templates@,transition,index as int + 1,error);
                }
                return Err(error);
            },""")
    body = replace_once(body,"        out.push((copied, event));","""
        proof {
            assert(vstd::pervasive::cloned(next,copied));
            assert(copied == next);
            assert(transition(old_state,templates@[index as int]) == Ok((next,event)));
        }
        out.push((copied, event));""")
    body = replace_once(body,"        index += 1;","""
        proof {
            assert(expand_prefix(initial,extended,transition) == Ok(out@));
        }
        index += 1;""")
    body = replace_once(body,"    Ok(out)","""
    proof { assert(templates@.take(templates@.len() as int) =~= templates@); }
    Ok(out)""")
    expand = emit(sig,body,"""
    requires obeys_clone_eq::<S>(),
        forall |s: &S, t: &T| #[trigger] apply.requires((s,t)),
        forall |s: &S, t: &T, result: Result<(S,E),X>|
            #[trigger] apply.ensures((s,t),result) ==> result == transition(*s,*t),
    ensures
        match out {
            Ok(trace) => expand_prefix(state_at_entry,templates@,transition) == Ok(trace@)
                && trace@.len() == templates@.len(),
            Err(error) => expand_prefix(state_at_entry,templates@,transition) == Err(error),
        },
""")
    sig,body = split_function(source,"replay_budget_fits")
    sig = sig.replace(" -> bool"," -> (out: bool)")
    budget = emit(sig,body,"    ensures out == (initial as int + added as int <= limit as int),")
    sticky = """
proof fn expansion_failure_sticky<S,T,E,X>(
    initial:S, templates:Seq<T>, transition:spec_fn(S,T)->Result<(S,E),X>, n:int, error:X,
)
    requires 0 <= n <= templates.len(),
        expand_prefix(initial,templates.take(n),transition) == Err(error),
    ensures expand_prefix(initial,templates,transition) == Err(error),
    decreases templates.len(),
{
    if n == templates.len() {
        assert(templates.take(n) =~= templates);
    } else {
        let prior = templates.drop_last();
        assert(prior.take(n) =~= templates.take(n));
        expansion_failure_sticky(initial,prior,transition,n,error);
    }
}
"""
    generated = ("use vstd::prelude::*;\nuse vstd::pervasive::obeys_clone_eq;\nverus! {\n"
                 + EXPANSION_SPEC + sticky + expand + budget + "\n}\n")
    qualify(args,out,manifest,save,"replay-expansion",generated,
            ["replay_expand_fold","replay_budget_fits"],3,
            {"replay_expand_fold":("out.push((copied, event));","let _ = (copied,event);"),
             "replay_budget_fits":("total <= limit","total < limit")})



# The concrete slow path and its checked prefix fold.  The caller builds
# one boundary marker per template; source-map population is separately
# named in the assurance ledger, not inferred from these collection contracts.
COST_SPEC = """
spec fn cost_delta(bytes:usize, old:usize, replacement:usize) -> Result<usize,Error> {
    if old > bytes || bytes as int-old as int+replacement as int > usize::MAX as int {
        Err(Error::Invariant)
    } else { Ok((bytes as int-old as int+replacement as int) as usize) }
}
spec fn cost_step<K>(
    state:(Result<Option<usize>,Error>,Map<K,usize>),
    cost:(Option<K>,usize,bool),limit:usize,
) -> (Result<Option<usize>,Error>,Map<K,usize>) {
    let (current,sizes)=state;
    let (key,replacement,boundary)=cost;
    match current {
        Ok(Some(bytes)) => {
            match key {
                Some(key) => {
                    if sizes.dom().contains(key) {
                        match cost_delta(bytes,sizes[key],replacement) {
                            Ok(next) => (Ok(Some(next)),sizes.insert(key,replacement)),
                            Err(error) => (Err(error),sizes),
                        }
                    } else { (Err(Error::Invariant),sizes) }
                },
                None => {
                    if boundary {
                        (if bytes > limit { Ok(None) } else { Ok(Some(bytes)) },sizes)
                    } else if bytes as int+replacement as int > usize::MAX as int {
                        (Err(Error::Limit),sizes)
                    } else { (Ok(Some((bytes as int+replacement as int) as usize)),sizes) }
                },
            }
        },
        other => (other,sizes),
    }
}
spec fn cost_fold<K>(
    initial:usize,sizes:Map<K,usize>,costs:Seq<(Option<K>,usize,bool)>,limit:usize,
) -> (Result<Option<usize>,Error>,Map<K,usize>)
    decreases costs.len(),
{
    if costs.len()==0 { (Ok(Some(initial)),sizes) }
    else { cost_step(cost_fold(initial,sizes,costs.drop_last(),limit),costs.last(),limit) }
}
spec fn cost_out(current:Result<Option<usize>,Error>) -> Result<bool,Error> {
    match current { Ok(Some(_)) => Ok(true), Ok(None) => Ok(false), Err(error) => Err(error) }
}
"""

def verify_exact_payloads(args,out,manifest,save):
    source=(ROOT / VM).read_text()
    if source.count("replay_exact_payloads(r.state.dynamic_bytes(), sizes, &costs, 32 * 1024 * 1024)") != 1:
        raise ValueError("exact replay cost caller drift")
    sig,body=split_function(source,"replay_payload_delta")
    sig=sig.replace(" -> Result<usize, Error>"," -> (out: Result<usize, Error>)")
    delta=emit(sig,body,"    ensures out == cost_delta(bytes,previous,replacement),")
    sig,body=split_function(source,"replay_exact_payloads")
    sig=sig.replace(" -> Result<bool, Error>"," -> (out: Result<bool, Error>)")
    body=replace_once(body,"    let mut sizes = sizes_at_entry;","    let ghost entry_sizes = sizes_at_entry@;\n    let mut sizes = sizes_at_entry;")
    body=replace_once(body,"    while index < costs.len() {","""
    while index < costs.len()
        invariant index <= costs.len(), entry_sizes == sizes_at_entry@,
            obeys_cmp::<K>(), obeys_cmp_concrete_eq::<K>(),
            borrowed_key_ordering_matches::<K,K>(), btree_map_inv(&sizes),
            cost_fold(initial,entry_sizes,costs@.take(index as int),limit) == (current,sizes@),
        decreases costs.len() - index,
    {""")
    body=replace_once(body,"        let (key, replacement, boundary) = costs[index];","""
        let ghost prior = (current,sizes@);
        let ghost extended = costs@.take(index as int + 1);
        let (key, replacement, boundary) = costs[index];
        proof {
            assert((key,replacement,boundary) == costs@[index as int]);
            assert(extended.drop_last() =~= costs@.take(index as int));
            assert(extended.last() == costs@[index as int]);
            reveal_with_fuel(cost_fold,2);
        }""")
    body=replace_once(body,"        index += 1;","""
        proof {
            assert((current,sizes@) == cost_step(prior,extended.last(),limit));
            assert(cost_fold(initial,entry_sizes,extended,limit) == (current,sizes@));
        }
        index += 1;""")
    body=replace_once(body,"    match current {","""
    proof { assert(costs@.take(costs@.len() as int) =~= costs@); }
    match current {""")
    fold=emit(sig,body,"""
    requires obeys_cmp::<K>(), obeys_cmp_concrete_eq::<K>(),
        borrowed_key_ordering_matches::<K,K>(), btree_map_inv(&sizes_at_entry),
    ensures out == cost_out(cost_fold(initial,sizes_at_entry@,costs@,limit).0),
""")
    generated= ("""use std::collections::BTreeMap;
use vstd::prelude::*;
use vstd::laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq};
use vstd::std_specs::btree::{btree_map_inv, borrowed_key_ordering_matches};
verus! {
broadcast use vstd::std_specs::btree::group_btree_axioms;
pub enum Error { InvalidInitial, Limit, Invariant, Terminal }
""" + COST_SPEC + delta + fold + "\n}\n")
    qualify(args,out,manifest,save,"replay-exact-payloads",generated,
            ["replay_exact_payloads"],3,
            {"replay_exact_payloads":("sizes.insert(key, replacement);","let _ = key;")})


RATIONAL_REFINEMENT = """
proof fn rational_add_sub_cancel(a:int,b:int,c:int,d:int,g:int,bd:int,dd:int)
    requires g>0,b==g*bd,d==g*dd,
    ensures a*d+c*b==g*(a*dd+c*bd),
        a*d-c*b==g*(a*dd-c*bd), b*d==g*(bd*d),
{
    assert(a*d+c*b==g*(a*dd+c*bd)
        && a*d-c*b==g*(a*dd-c*bd)
        && b*d==g*(bd*d)) by(nonlinear_arith)
        requires b==g*bd,d==g*dd {}
}

proof fn rational_mul_div_cancel(a:int,b:int,c:int,d:int,g:int,h:int,
    ar:int,br:int,cr:int,dr:int)
    requires g>0,h>0,a==g*ar,d==g*dr,c==h*cr,b==h*br,
    ensures a*c==(g*h)*(ar*cr),b*d==(g*h)*(br*dr),
{
    assert(a*c==(g*h)*(ar*cr) && b*d==(g*h)*(br*dr))
        by(nonlinear_arith) requires a==g*ar,d==g*dr,c==h*cr,b==h*br {}
}

// The shared 64*w*w preflight dominates the normalization 4*n*d
// check when direct and cancelled products satisfy their bit-size bounds.
// The BigInt bit-size and gcd contracts remain a separately named dependency
// proof boundary, not an axiom of the interpreter.
proof fn rational_normalization_budget(width:int,n:int,d:int,max_bits:int,max_work:int)
    requires 1<=width<=max_bits, 0<=n<=2*width+1, 1<=d<=2*width,
        64*width*width<=max_work,
    ensures n<=2*max_bits+1,d<=2*max_bits+1,
        4*(if n==0 { 1 } else { n })*d<=max_work,
{
    let nn=if n==0 { 1 } else { n };
    assert(1<=nn<=2*width+1);
    assert(4*nn*d<=64*width*width) by(nonlinear_arith)
        requires width>=1,1<=nn<=2*width+1,1<=d<=2*width {}
}

// Bézout certificates express coprimality without admitting a gcd axiom.
// Given two normalized pairs with equal cross-products, their canonical
// numerators and positive denominators are identical.
proof fn rational_canonical_unique(x:int,b:int,y:int,d:int,u:int,v:int,r:int,s:int)
    requires b>0,d>0,x*d==y*b,u*x+v*b==1,r*y+s*d==1,
    ensures x==y,b==d,
{
    let k=u*y+v*d;
    let l=r*x+s*b;
    assert(d==b*k) by(nonlinear_arith)
        requires x*d==y*b,u*x+v*b==1,k==u*y+v*d {}
    assert(b==d*l) by(nonlinear_arith)
        requires x*d==y*b,r*y+s*d==1,l==r*x+s*b {}
    assert(k>=1 && l>=1) by(nonlinear_arith)
        requires b>0,d>0,d==b*k,b==d*l {}
    assert(b==d) by(nonlinear_arith)
        requires b>0,d>0,d==b*k,b==d*l,k>=1,l>=1 {}
    assert(x==y) by(nonlinear_arith) requires b==d,b>0,x*d==y*b {}
}
"""

def verify_rational_refinement(args,out,manifest,save):
    # Source-lock the actual distinct production rational algorithms and
    # their shared preflight. This group checks the integer algebraic layer,
    # not the external BigInt representation or its operations.
    exact=(ROOT / "crates/janus-exact/src/lib.rs").read_text()
    for token in ("limits.work(width, width, 64)?;",
                  "limits.work(n.bits(), d.bits(), 4)?;",
                  "(Path::Reference, Op::Add) => (a * d + c * b, b * d),",
                  "(Path::Reference, Op::Sub) => (a * d - c * b, b * d),",
                  "let g = b.gcd(d);",
                  "let bd = b / &g;",
                  "let dd = d / &g;",
                  "(n, &bd * d)",
                  "((a / &g) * (c / &h), (b / &h) * (d / &g))",
                  "        Self::normalize(n, den, limits)\n    }"):
        if exact.count(token)!=1:
            raise ValueError(f"rational algorithm source drift: {token}")
    generated="use vstd::prelude::*;\nverus! {\n"+RATIONAL_REFINEMENT+"\n}\n"
    target=out/"rational_refinement.rs"
    target.write_text(generated)
    proofs=re.findall(r"(?m)^proof fn (\w+)",generated)
    queries=len(re.findall(r"by\(nonlinear_arith\)",generated))
    if len(proofs)!=4 or queries!=8:
        raise ValueError("rational proof inventory drift")
    ev={"generated_sha256":arithmetic.digest(target.read_bytes()),"functions":[],
        "positive":"NOT_RUN","mutations":{},"proofs":proofs,
        "auxiliary_obligations":queries,
        "scope":"integer cancellation, shared resource bound and canonical uniqueness; external BigInt operations and bit-length correspondence open"}
    manifest["engines"]["rational-refinement"]=ev
    save()
    code,log=arithmetic.verify(args.verus.resolve(),target,out/"positive.log")
    expected=len(proofs)+queries
    if code or not re.search(rf"verification results::\s*{expected} verified,\s*0 errors",log):
        ev["positive"]="FAIL"
        save()
        raise SystemExit(f"rational refinement proof failed or count drift (expected {expected})")
    ev["positive"]="PASS"
    save()

CORE_THEOREMS = """
// The only quantified variable is the prefix length. The prior trace is
// obtained from the expansion specification, not independently quantified.
spec fn replay_local_match<S,T,E,X>(
    entry:S, prior:Result<Seq<(S,E)>,X>, template:T,
    recorded:spec_fn(S,T)->Result<(S,E),X>,
    fresh:spec_fn(S,T)->Result<(S,E),X>,
) -> bool {
    match prior {
        Err(_) => true,
        Ok(trace) => {
            let state = if trace.len()==0 { entry } else { trace.last().0 };
            recorded(state,template) == fresh(state,template)
        },
    }
}

proof fn replay_transition_refinement<S,T,E,X>(
    entry:S, templates:Seq<T>,
    recorded:spec_fn(S,T)->Result<(S,E),X>,
    fresh:spec_fn(S,T)->Result<(S,E),X>,
)
    requires forall |i:int| 0 <= i < templates.len() ==>
        replay_local_match(entry,#[trigger] expand_prefix(entry,templates.take(i),recorded),
                           templates[i],recorded,fresh),
    ensures expand_prefix(entry,templates,recorded) == expand_prefix(entry,templates,fresh),
    decreases templates.len(),
{
    if templates.len()>0 {
        let shorter=templates.drop_last();
        assert forall |i:int| 0 <= i < shorter.len() implies
            replay_local_match(entry,#[trigger] expand_prefix(entry,shorter.take(i),recorded),
                               shorter[i],recorded,fresh) by {
            assert(shorter.take(i) =~= templates.take(i));
            assert(shorter[i]==templates[i]);
            assert(replay_local_match(entry,expand_prefix(entry,templates.take(i),recorded),
                                      templates[i],recorded,fresh));
        }
        replay_transition_refinement(entry,shorter,recorded,fresh);
        let i=templates.len() as int-1;
        assert(templates.take(i) =~= shorter);
        assert(templates[i]==templates.last());
        assert(replay_local_match(entry,expand_prefix(entry,shorter,recorded),
                                  templates.last(),recorded,fresh));
        reveal_with_fuel(expand_prefix,2);
        match expand_prefix(entry,shorter,recorded) {
            Err(_) => {},
            Ok(prior) => {
                let state = if prior.len()==0 { entry } else { prior.last().0 };
                assert(recorded(state,templates.last()) == fresh(state,templates.last()));
            },
        }
    }
}

// Full extensional map equality, not merely a selected query key.
// The map view represents logical guest values; sparse deletion is projected
// separately, because an absent heap cell denotes the declared default.
spec fn replay_final_overlay<K,V>(entry:Map<K,V>, writes:Map<K,V>) -> Map<K,V> {
    Map::new(entry.dom().union(writes.dom()),
             |k:K| if writes.dom().contains(k) { writes[k] } else { entry[k] })
}

proof fn replay_final_map_correspondence<K,V>(
    source:Map<K,V>, alternate:Map<K,V>, events:Seq<(K,bool,V)>,
)
    requires replay_valid_trace(source,events), replay_agrees(alternate,replay_summary(events).0),
    ensures replay_valid_trace(alternate,events),
        replay_fresh_map(alternate,events) =~=
            replay_final_overlay(alternate,replay_summary(events).1),
{
    replay_trace_substitution(source,alternate,events);
    let sequential=replay_fresh_map(alternate,events);
    let overlay=replay_final_overlay(alternate,replay_summary(events).1);
    assert forall |k:K| #[trigger] sequential.dom().contains(k) == overlay.dom().contains(k) by {
        replay_map_overlay(alternate,events,k);
    }
    assert forall |k:K| #[trigger] sequential.dom().contains(k) implies sequential[k]==overlay[k] by {
        replay_map_overlay(alternate,events,k);
    }
    assert(sequential =~= overlay);
}

// A sparse heap replacement by its default deletes the cell without
// changing its logical value; non-target keys remain unchanged.
spec fn replay_logical_heap<K,V>(heap:Map<K,V>,key:K,default:V) -> V {
    if heap.dom().contains(key) { heap[key] } else { default }
}

proof fn replay_sparse_default_correspondence<K,V>(
    heap:Map<K,V>, key:K, value:V, default:V, query:K,
)
    ensures replay_logical_heap(map_replace(heap,key,
                if value==default { None } else { Some(value) }),query,default)
            == if query==key { value } else { replay_logical_heap(heap,query,default) },
{
    if query==key {
        if value==default {} else {}
    } else {
        if value==default {} else {}
    }
}

spec fn register_entry<T>(before:Seq<T>, after:Seq<T>, forward:bool) -> Seq<T> {
    if forward { before } else { after }
}

proof fn register_diff_prefix<T>(before:Seq<T>, after:Seq<T>, n:int, forward:bool)
    requires before.len() == after.len(), before.len() <= usize::MAX, 0 <= n <= before.len(),
    ensures
        reg_fold(register_entry(before,after,forward),reg_diff(before,after,n),forward).0,
        forall |i:int| 0 <= i < before.len() ==>
            #[trigger] reg_fold(register_entry(before,after,forward),reg_diff(before,after,n),forward).1[i]
                == if i < n { if forward { after[i] } else { before[i] } }
                   else { if forward { before[i] } else { after[i] } },
        reg_fold(register_entry(before,after,forward),reg_diff(before,after,n),forward).1.len() == before.len(),
    decreases n,
{
    let entry = register_entry(before,after,forward);
    if n > 0 {
        register_diff_prefix(before,after,n-1,forward);
        let prior = reg_diff(before,after,n-1);
        let previous = reg_fold(entry,prior,forward).1;
        assert(previous[n-1] == entry[n-1]);
        reveal_with_fuel(reg_diff,2);
        if before[n-1] != after[n-1] {
            assert(0 <= n-1 < before.len());
            assert(n-1 <= usize::MAX);
            assert(((n-1) as usize) as int == n-1);
            assert(previous.len() == before.len());
            assert(reg_fold(entry,prior,forward) == (true,previous));
            let extended = prior.push(((n-1) as usize,before[n-1],after[n-1]));
            assert(extended.drop_last() =~= prior);
            assert(extended.last() == ((n-1) as usize,before[n-1],after[n-1]));
            reveal_with_fuel(reg_fold,2);
            assert(reg_fold(entry,extended,forward) ==
                (true,previous.update(n-1,if forward { after[n-1] } else { before[n-1] })));
        }
        assert forall |i:int| 0 <= i < before.len() implies
            #[trigger] reg_fold(entry,reg_diff(before,after,n),forward).1[i] ==
                if i < n { if forward { after[i] } else { before[i] } }
                else { entry[i] } by {
            if i == n-1 {} else { assert(previous[i] == if i < n-1 {
                if forward { after[i] } else { before[i] }
            } else { entry[i] }); }
        }
    }
}
proof fn register_diff_roundtrip<T>(before:Seq<T>, after:Seq<T>)
    requires before.len() == after.len(), before.len() <= usize::MAX,
    ensures reg_fold(before,reg_diff(before,after,before.len() as int),true) == (true,after),
        reg_fold(after,reg_diff(before,after,before.len() as int),false) == (true,before),
{
    register_diff_prefix(before,after,before.len() as int,true);
    register_diff_prefix(before,after,before.len() as int,false);
    assert(reg_fold(before,reg_diff(before,after,before.len() as int),true).1 =~= after);
    assert(reg_fold(after,reg_diff(before,after,before.len() as int),false).1 =~= before);
}

// History: a single changed register is reversible, with every other
// location preserved. Sequence equality is extensional.
proof fn register_update_inverse<T>(before:Seq<T>, index:int, replacement:T)
    requires 0 <= index < before.len(),
    ensures before.update(index,replacement).update(index,before[index]) =~= before,
{
    let restored = before.update(index,replacement).update(index,before[index]);
    assert forall |i:int| 0 <= i < before.len() implies #[trigger] restored[i] == before[i] by {
        if i == index {} else {}
    }
}

// History: sparse insert and delete are inverse when the original optional
// value is retained; the original key domain is restored too.
proof fn heap_update_inverse<K,V>(before:Map<K,V>, key:K, replacement:Option<V>)
    ensures map_replace(map_replace(before,key,replacement),key,map_value(before,key)) =~= before,
{
    let restored = map_replace(map_replace(before,key,replacement),key,map_value(before,key));
    assert forall |k:K| #[trigger] restored.dom().contains(k) == before.dom().contains(k) by {
        if k == key { match map_value(before,key) { Some(_) => {}, None => {} } }
    }
    assert forall |k:K| #[trigger] before.dom().contains(k) implies restored[k] == before[k] by {
        if k == key {} else {}
    }
}

// A patch to one branch head leaves every other branch unchanged.
proof fn branch_head_isolation<T>(heads:Seq<T>, branch:int, target:T, other:int)
    requires 0 <= branch < heads.len(), 0 <= other < heads.len(), branch != other,
    ensures heads.update(branch,target)[other] == heads[other],
{
}

// Append-only arena publication cannot change existing nodes.
proof fn retained_history_node<T>(nodes:Seq<T>, next:T, i:int)
    requires 0 <= i < nodes.len(),
    ensures nodes.push(next)[i] == nodes[i],
{
}

// Induction on decreasing parent indices: any valid parent chain has length
// bounded by its starting index plus one; no circular ancestry is possible.
spec fn decreasing_chain(path:Seq<nat>) -> bool {
    forall |i:int| 0 <= i && i+1 < path.len() ==> path[i+1] < #[trigger] path[i]
}
proof fn history_parent_termination(path:Seq<nat>)
    requires path.len() > 0, decreasing_chain(path),
    ensures path.len() <= path[0]+1,
    decreases path.len(),
{
    if path.len() > 1 {
        let tail = path.drop_first();
        assert forall |i:int| 0 <= i && i+1 < tail.len() implies tail[i+1] < #[trigger] tail[i] by {
            assert(path[i+2] < path[i+1]);
        }
        history_parent_termination(tail);
        assert(tail[0] < path[0]);
    }
}

// A scheduled intervention cannot be crossed by an admitted segment.
// Relative length is used, never a source branch's absolute step.
proof fn intervention_boundary(step:int, scheduled:int, length:int)
    requires step <= scheduled, 0 < length <= scheduled-step,
    ensures step+length <= scheduled,
{
}

// Replay: the sum of nonnegative replacement/emission costs provides a
// conservative cap for every intermediate state, including sparse deletion.
spec fn prefix_added(costs:Seq<nat>) -> nat
    decreases costs.len(),
{
    if costs.len() == 0 { 0 }
    else { prefix_added(costs.drop_last()) + costs.last() }
}
proof fn resource_prefix_bound(costs:Seq<nat>, n:int)
    requires 0 <= n <= costs.len(),
    ensures prefix_added(costs.take(n)) <= prefix_added(costs),
    decreases costs.len(),
{
    if n == costs.len() {
        assert(costs.take(n) =~= costs);
    } else {
        assert(costs.drop_last().take(n) =~= costs.take(n));
        resource_prefix_bound(costs.drop_last(),n);
    }
}
proof fn replay_resource_preservation(initial:nat, costs:Seq<nat>, actual:Seq<nat>, limit:nat)
    requires actual.len() == costs.len()+1, actual[0] == initial,
        initial + prefix_added(costs) <= limit,
        forall |i:int| 0 <= i < costs.len() ==> actual[i+1] <= actual[i]+#[trigger] costs[i],
    ensures forall |i:int| 0 <= i < actual.len() ==> #[trigger] actual[i] <= limit,
    decreases costs.len(),
{
    if costs.len() > 0 {
        let shorter = costs.drop_last();
        let states = actual.drop_last();
        assert forall |i:int| 0 <= i < shorter.len() implies states[i+1] <= states[i]+#[trigger] shorter[i] by {
            assert(actual[i+1] <= actual[i]+costs[i]);
        }
        replay_resource_preservation(initial,shorter,states,limit);
        // Stronger inductive budget statement is used for the last transition.
        resource_actual_prefix(initial,costs,actual);
        assert(actual.last() <= initial+prefix_added(costs));
        assert forall |i:int| 0 <= i < actual.len() implies #[trigger] actual[i] <= limit by {
            if i < states.len() { assert(actual[i] == states[i]); }
            else { assert(i == actual.len()-1); }
        }
    }
}
proof fn resource_actual_prefix(initial:nat,costs:Seq<nat>,actual:Seq<nat>)
    requires actual.len() == costs.len()+1, actual[0] == initial,
        forall |i:int| 0 <= i < costs.len() ==> actual[i+1] <= actual[i]+#[trigger] costs[i],
    ensures actual.last() <= initial+prefix_added(costs),
    decreases costs.len(),
{
    if costs.len() > 0 {
        let shorter=costs.drop_last();
        let states=actual.drop_last();
        assert forall |i:int| 0 <= i < shorter.len() implies states[i+1] <= states[i]+#[trigger] shorter[i] by {
            assert(actual[i+1] <= actual[i]+costs[i]);
        }
        resource_actual_prefix(initial,shorter,states);
        assert(actual[costs.len() as int] <= actual[costs.len() as int-1]+costs.last());
    }
}

// Relative step/fuel composition for any admitted segment; the terminal
// status itself is handled by the extracted replay_final_metadata contract.
proof fn relative_metadata_composition(step:nat,fuel:nat,a:nat,b:nat)
    requires a+b <= fuel,
    ensures (step+a)+b == step+(a+b),
        ((fuel-a) as nat - b) as nat == (fuel-(a+b)) as nat,
{
}

// A deterministic transition evaluated on equal inputs yields equal results.
// This is a conditional congruence, not proof that both Rust engines implement
// the same transition for every instruction.
proof fn deterministic_transition_congruence<S,T,E,X>(
    transition:spec_fn(S,T)->Result<(S,E),X>, source:S,alternate:S, a:T,b:T,
)
    requires source == alternate, a == b,
    ensures transition(source,a) == transition(alternate,b),
{
}

// Central map-level theorem: dependencies preserve every observed read,
// and the last-write overlay preserves every untouched alternate-entry cell.
// This does not assume equality of entire alternate and source states.
proof fn counterfactual_replay_core<K,V>(
    source:Map<K,V>, alternate:Map<K,V>, events:Seq<(K,bool,V)>, query:K,
)
    requires replay_valid_trace(source,events), replay_agrees(alternate,replay_summary(events).0),
    ensures replay_valid_trace(alternate,events),
        map_value(replay_fresh_map(alternate,events),query) ==
            if replay_summary(events).1.dom().contains(query) {
                Some(replay_summary(events).1[query])
            } else { map_value(alternate,query) },
{
    replay_map_theorem(source,alternate,events,query);
}
proof fn replay_certificate_composition<K,V,S,T,E,X,O>(
    source:Map<K,V>,alternate:Map<K,V>,events:Seq<(K,bool,V)>,
    entry:S,templates:Seq<T>,
    recorded:spec_fn(S,T)->Result<(S,E),X>,
    fresh:spec_fn(S,T)->Result<(S,E),X>,
    output:Seq<O>,first:Seq<O>,second:Seq<O>,step:nat,fuel:nat,a:nat,b:nat,
)
    requires replay_valid_trace(source,events),
        replay_agrees(alternate,replay_summary(events).0),
        forall |i:int| 0<=i<templates.len() ==>
            replay_local_match(entry,#[trigger] expand_prefix(entry,templates.take(i),recorded),
                               templates[i],recorded,fresh),
        a+b<=fuel, a+b==templates.len(),
    ensures
        replay_valid_trace(alternate,events),
        replay_fresh_map(alternate,events) =~=
            replay_final_overlay(alternate,replay_summary(events).1),
        expand_prefix(entry,templates,recorded)==expand_prefix(entry,templates,fresh),
        (output+first)+second =~= output+(first+second),
        ((output+first)+second).take(output.len() as int) =~= output,
        (step+a)+b==step+templates.len(),
        ((fuel-a) as nat-b) as nat==(fuel-templates.len()) as nat,
{
    replay_final_map_correspondence(source,alternate,events);
    replay_transition_refinement(entry,templates,recorded,fresh);
    replay_output_composition(output,first,second);
    relative_metadata_composition(step,fuel,a,b);
}

"""


def verify_composition(args,out,manifest,save,replay_lemmas,replay_composition,reg_specs,heap_specs):
    # Reuse the exact previously qualified replay definitions, not an alternative
    # semantics. Register/heap fold definitions are identical to the production
    # adapter contracts. Proof inventory and recursive termination counts are
    # fixed before execution.
    generated = ("use vstd::prelude::*;\nverus! {\n"+replay_lemmas+replay_composition
                 +reg_specs+heap_specs+EXPANSION_SPEC+CORE_THEOREMS+"\n}\n")
    target=out/"core_composition.rs"
    target.write_text(generated)
    proofs=re.findall(r"(?m)^proof fn (\w+)", generated)
    recursive_specs=["replay_last_write","replay_sequential_cell","replay_summary","replay_fresh_map",
                     "replay_valid_trace","reg_fold","reg_diff","heap_fold","prefix_added","expand_prefix"]
    if len(proofs)!=30 or len(set(proofs))!=30:
        raise ValueError("core theorem inventory drift")
    ev={"generated_sha256":arithmetic.digest(target.read_bytes()),"functions":[],
        "positive":"NOT_RUN","mutations":{},"proofs":proofs,"recursive_specifications":recursive_specs,
        "scope":"conditional history, resource, counterfactual map-level and ordered transition composition"}
    manifest["engines"]["core-composition"]=ev
    save()
    expected=len(proofs)+len(recursive_specs)
    code,log=arithmetic.verify(args.verus.resolve(),target,out/"positive.log")
    if code or not re.search(rf"verification results::\s*{expected} verified,\s*0 errors",log):
        ev["positive"]="FAIL"
        save()
        raise SystemExit(f"core composition proof failed or count drift (expected {expected})")
    ev["positive"]="PASS"
    save()
