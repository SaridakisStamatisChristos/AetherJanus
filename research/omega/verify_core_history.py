"""Whole-operation history delta and publication verification.

The production functions are extracted from committed Rust source. Explicit
generic equality/clone/ordering laws are premises, not application axioms.
The caller applies partial delta folds to a detached state and publishes only
after success. Digest integrity and concrete guest value laws remain separate.
"""
from pathlib import Path
from verify_replay_adapters import split_function, replace_once, emit, qualify

ROOT = Path(__file__).resolve().parents[2]
HISTORY = "crates/janus-history/src/lib.rs"
PERSISTENT = "crates/janus-history/src/persistent.rs"

PRELUDE = """use std::collections::BTreeMap;
use vstd::prelude::*;
use vstd::laws_eq::obeys_concrete_eq;
use vstd::laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq};
use vstd::pervasive::obeys_clone_eq;
use vstd::std_specs::btree::{btree_map_inv, borrowed_key_ordering_matches};
verus! {
broadcast use {
    vstd::std_specs::btree::group_btree_axioms,
    vstd::laws_eq::lemma_ref_obeys_concrete_eq,
};
"""


def exact(source, name, return_type, contract):
    sig, body = split_function(source, name)
    sig = replace_once(sig, " -> " + return_type, " -> (out: " + return_type + ")")
    return emit(sig, body, contract)


def direction(source):
    return exact(source, "delta_direction", "(T, T)",
                 "    ensures out == (if forward { (before,after) } else { (after,before) }),")


def support_register(source):
    return direction(source) + exact(source, "delta_replace", "bool", """
    ensures out == matched,
        *final(slot) == if matched { replacement } else { *old(slot) },
""")


REG_SPECS = """
spec fn reg_fold<T>(initial: Seq<T>, changes: Seq<(usize,T,T)>, forward: bool) -> (bool,Seq<T>)
    decreases changes.len(),
{
    if changes.len() == 0 { (true,initial) }
    else {
        let (ok,state) = reg_fold(initial,changes.drop_last(),forward);
        let (i,a,b) = changes.last();
        let (expected,replacement) = if forward { (a,b) } else { (b,a) };
        if !ok || i as int >= state.len() || state[i as int] != expected {
            (false,state)
        } else { (true,state.update(i as int,replacement)) }
    }
}

spec fn reg_diff<T>(before: Seq<T>, after: Seq<T>, n: int) -> Seq<(usize,T,T)>
    decreases n,
{
    if n <= 0 { Seq::empty() }
    else {
        let prev = reg_diff(before,after,n-1);
        if before[n-1] == after[n-1] { prev }
        else { prev.push(((n-1) as usize,before[n-1],after[n-1])) }
    }
}
"""


def verify_registers(args, out, manifest, save):
    source = (ROOT / HISTORY).read_text()
    for token in ("delta_apply_registers(&mut n.registers, &self.regs, forward)",
                  "delta_build_registers(&a.registers, &b.registers)"):
        if source.count(token) != 1:
            raise ValueError(f"register delta caller drift: {token}")
    sig, body = split_function(source, "delta_apply_registers")
    sig = sig.replace(" -> usize", " -> (out: usize)")
    body = replace_once(body, "    let mut index = 0;\n    while index < changes.len() {", """
    proof { reveal(obeys_concrete_eq); }
    let ghost initial = registers@;
    let mut index = 0;
    while index < changes.len()
        invariant index <= changes.len(),
            initial == old(registers)@,
            registers@.len() == initial.len(),
            obeys_concrete_eq::<T>(), obeys_clone_eq::<T>(),
            reg_fold(initial,changes@.take(index as int),forward) == (true,registers@),
        decreases changes.len() - index,
    {""")
    body = replace_once(body, "        let (i, a, b) = &changes[index];", """
        let ghost prior = registers@;
        let (i, a, b) = &changes[index];
        let ghost extended = changes@.take(index as int + 1);
        proof {
            reveal(obeys_concrete_eq);
            assert((*i,*a,*b) == changes@[index as int]);
            assert(extended.drop_last() =~= changes@.take(index as int));
            assert(extended.last() == (*i,*a,*b));
            reveal_with_fuel(reg_fold,2);
        }""")
    body = replace_once(body, "        if *i >= registers.len() {\n            return index;", """
        if *i >= registers.len() {
            proof { assert(reg_fold(initial,extended,forward) == (false,prior)); }
            return index;""")
    body = replace_once(body, "        let copied = y.clone();", """
        let copied = y.clone();
        proof {
            assert(vstd::pervasive::cloned(*y,copied));
            assert(copied == *y);
            assert(matched == (prior[*i as int] == *x));
        }""")
    body = replace_once(body, "        if !delta_replace(&mut registers[*i], matched, copied) {\n            return index;", """
        if !delta_replace(&mut registers[*i], matched, copied) {
            proof {
                assert(registers@ =~= prior);
                assert(reg_fold(initial,extended,forward) == (false,prior));
            }
            return index;""")
    body = replace_once(body, "        index += 1;", """
        proof {
            assert(registers@ =~= prior.update(*i as int,*y));
            assert(reg_fold(initial,extended,forward) == (true,registers@));
        }
        index += 1;""")
    apply = emit(sig, body, """
    requires obeys_concrete_eq::<T>(), obeys_clone_eq::<T>(),
    ensures out <= changes@.len(),
        reg_fold(old(registers)@,changes@.take(out as int),forward) == (true,final(registers)@),
        out < changes@.len() ==>
            reg_fold(old(registers)@,changes@.take(out as int + 1),forward) == (false,final(registers)@),
""")
    sig, body = split_function(source, "delta_build_registers")
    sig = sig.replace(" -> Option<Vec<(usize, T, T)>>", " -> (out: Option<Vec<(usize, T, T)>>)")
    body = replace_once(body, "    while index < before.len() {", """
    while index < before.len()
        invariant index <= before.len(), before@.len() == after@.len(),
            obeys_concrete_eq::<T>(), obeys_clone_eq::<T>(),
            changes@ == reg_diff(before@,after@,index as int),
        decreases before.len() - index,
    {""")
    body = replace_once(body, "        if before[index] != after[index] {", """
        let ghost prior = changes@;
        proof { reveal(obeys_concrete_eq); }
        if before[index] != after[index] {""")
    body = replace_once(body, "            changes.push((index, a, b));", """
            proof {
                assert(vstd::pervasive::cloned(before@[index as int],a));
                assert(vstd::pervasive::cloned(after@[index as int],b));
                assert(a == before@[index as int] && b == after@[index as int]);
            }
            changes.push((index, a, b));""")
    body = replace_once(body, "        index += 1;", """
        proof {
            reveal_with_fuel(reg_diff,2);
            assert(reg_diff(before@,after@,index as int + 1) ==
                if before@[index as int] == after@[index as int] { prior }
                else { prior.push((index,before@[index as int],after@[index as int])) });
            assert(changes@ == reg_diff(before@,after@,index as int + 1));
        }
        index += 1;""")
    build = emit(sig, body, """
    requires obeys_concrete_eq::<T>(), obeys_clone_eq::<T>(),
    ensures out.is_some() == (before@.len() == after@.len()),
        out.is_some() ==> out.unwrap()@ == reg_diff(before@,after@,before@.len() as int),
""")
    generated = PRELUDE + REG_SPECS + support_register(source) + apply + build + "\n}\n"
    qualify(args,out,manifest,save,"history-register-fold",generated,
            ["delta_apply_registers","delta_build_registers"],6,
            {"delta_apply_registers":("let matched = &registers[*i] == x;","let matched = true;"),
             "delta_build_registers":("changes.push((index, a, b));","changes.push((index, b, a));")})


HEAP_SPECS = """
spec fn map_value<K,V>(m: Map<K,V>, key: K) -> Option<V> {
    if m.dom().contains(key) { Some(m[key]) } else { None }
}

spec fn map_replace<K,V>(m: Map<K,V>, key: K, value: Option<V>) -> Map<K,V> {
    match value { Some(v) => m.insert(key,v), None => m.remove(key) }
}

spec fn heap_fold<T>(initial: Map<u32,T>, changes: Seq<(u32,Option<T>,Option<T>)>, forward: bool)
    -> (bool,Map<u32,T>)
    decreases changes.len(),
{
    if changes.len() == 0 { (true,initial) }
    else {
        let (ok,state) = heap_fold(initial,changes.drop_last(),forward);
        let (key,a,b) = changes.last();
        let (expected,replacement) = if forward { (a,b) } else { (b,a) };
        if !ok || map_value(state,key) != expected { (false,state) }
        else { (true,map_replace(state,key,replacement)) }
    }
}
"""


def verify_heap(args,out,manifest,save):
    source = (ROOT / HISTORY).read_text()
    if source.count("delta_apply_heap(&mut n.heap, &self.heap, forward)") != 1:
        raise ValueError("heap delta caller drift")
    sig, body = split_function(source,"delta_apply_heap")
    sig = sig.replace(" -> usize"," -> (out: usize)")
    body = replace_once(body, "    let mut index = 0;\n    while index < changes.len() {", """
    let ghost initial = heap@;
    let mut index = 0;
    while index < changes.len()
        invariant index <= changes.len(),
            obeys_concrete_eq::<T>(), obeys_clone_eq::<T>(),
            obeys_cmp::<u32>(), obeys_cmp_concrete_eq::<u32>(),
            borrowed_key_ordering_matches::<u32,u32>(), btree_map_inv(&*heap),
            initial == old(heap)@,
            heap_fold(initial,changes@.take(index as int),forward) == (true,heap@),
        decreases changes.len() - index,
    {""")
    body = replace_once(body,"        let (key, a, b) = &changes[index];","""
        let ghost prior = heap@;
        let (key, a, b) = &changes[index];
        let ghost extended = changes@.take(index as int + 1);
        proof {
            reveal(obeys_concrete_eq);
            assert((*key,*a,*b) == changes@[index as int]);
            assert(extended.drop_last() =~= changes@.take(index as int));
            assert(extended.last() == (*key,*a,*b));
            reveal_with_fuel(heap_fold,2);
        }""")
    body = replace_once(body,"        if !matched {","""
        proof { assert(matched == (map_value(prior,*key) == *expected)); }
        if !matched {""")
    body = replace_once(body,"            return index;","""
            proof { assert(heap_fold(initial,extended,forward) == (false,heap@)); }
            return index;""")
    body = replace_once(body,"                heap.insert(*key, copied);","""
                proof {
                    assert(vstd::pervasive::cloned(*value,copied));
                    assert(copied == *value);
                }
                heap.insert(*key, copied);""")
    body = replace_once(body,"        index += 1;","""
        proof {
            assert(heap@ =~= map_replace(prior,*key,*replacement));
            assert(heap_fold(initial,extended,forward) == (true,heap@));
        }
        index += 1;""")
    operation = emit(sig,body,"""
    requires obeys_concrete_eq::<T>(), obeys_clone_eq::<T>(),
        obeys_cmp::<u32>(), obeys_cmp_concrete_eq::<u32>(),
        borrowed_key_ordering_matches::<u32,u32>(), btree_map_inv(old(heap)),
    ensures btree_map_inv(final(heap)), out <= changes@.len(),
        heap_fold(old(heap)@,changes@.take(out as int),forward) == (true,final(heap)@),
        out < changes@.len() ==>
            heap_fold(old(heap)@,changes@.take(out as int + 1),forward) == (false,final(heap)@),
""")
    generated = PRELUDE + HEAP_SPECS + direction(source) + operation + "\n}\n"
    qualify(args,out,manifest,save,"history-heap-fold",generated,["delta_apply_heap"],3,
            {"delta_apply_heap":("heap.insert(*key, copied);","let _ = copied;")})


def verify_output(args,out,manifest,save):
    source = (ROOT / HISTORY).read_text()
    if source.count("delta_apply_output(&mut n.output, self.old_output_len, &self.append, forward)") != 1:
        raise ValueError("output delta caller drift")
    undo = exact(source,"delta_output_undo","bool","""
    ensures out == (prefix as int <= old(output)@.len() && suffix_matches),
        final(output)@ == if out { old(output)@.take(prefix as int) } else { old(output)@ },
""")
    sig,body = split_function(source,"delta_apply_output")
    sig = sig.replace(" -> bool"," -> (out: bool)")
    body = replace_once(body,"        output.extend_from_slice(append);","""
        let ghost prior = output@;
        output.extend_from_slice(append);
        proof {
            assert forall |i:int| 0 <= i < output@.len() implies
                output@[i] == (prior + append@)[i] by {
                if i < prior.len() {} else {
                    assert(vstd::pervasive::cloned(append@[i-prior.len()],output@[i]));
                }
            }
            assert(output@ =~= prior + append@);
        }""")
    body = replace_once(body,"    while index < append.len() {","""
    while index < append.len()
        invariant index <= append.len(), prefix <= output.len(),
            output@ == old(output)@, output@.len() - prefix as int == append@.len(),
            obeys_concrete_eq::<T>(),
            forall |j:int| 0 <= j < index ==> output@[prefix as int + j] == append@[j],
        decreases append.len() - index,
    {""")
    body = replace_once(body,"        if output[prefix + index] != append[index] {\n            return false;","""
        proof { reveal(obeys_concrete_eq); }
        if output[prefix + index] != append[index] {
            proof {
                assert(output@[prefix as int + index as int] != append@[index as int]);
                assert(!(output@.skip(prefix as int) =~= append@));
            }
            return false;""")
    body = replace_once(body,"        index += 1;","""
        proof { assert(output@[prefix as int + index as int] == append@[index as int]); }
        index += 1;""")
    body = replace_once(body,"    delta_output_undo(output, prefix, true)","""
    proof { assert(output@.skip(prefix as int) =~= append@); }
    delta_output_undo(output, prefix, true)""")
    operation = emit(sig,body,"""
    requires obeys_concrete_eq::<T>(), obeys_clone_eq::<T>(),
    ensures
        out == if forward { old(output)@.len() == prefix }
            else { prefix <= old(output)@.len() && old(output)@.skip(prefix as int) =~= append@ },
        final(output)@ == if !out { old(output)@ }
            else if forward { old(output)@ + append@ }
            else { old(output)@.take(prefix as int) },
""")
    generated = PRELUDE + undo + operation + "\n}\n"
    qualify(args,out,manifest,save,"history-output-fold",generated,["delta_apply_output"],2,
            {"delta_apply_output":("output.extend_from_slice(append);","let _ = append;")})


def verify_publication(args,out,manifest,save):
    source = (ROOT / HISTORY).read_text()
    for token in ("if !history_publish(", "history_fork_branch(&mut self.branches",
                  "history_common_prefix(&a, &b)"):
        if source.count(token) != 1:
            raise ValueError(f"history publication caller drift: {token}")
    publish = exact(source,"history_publish","bool","""
    ensures out == (branch < old(heads)@.len()),
        final(nodes)@ == if out { old(nodes)@.push(entry.0) } else { old(nodes)@ },
        final(heads)@ == if out { old(heads)@.update(branch as int,entry.1) } else { old(heads)@ },
        *final(used) == if out { entry.2 } else { *old(used) },
""")
    fork = exact(source,"history_fork_branch","Option<usize>","""
    ensures out == if old(heads)@.len() < limit { Some(old(heads)@.len() as usize) } else { None },
        final(heads)@ == if out.is_some() { old(heads)@.push(target) } else { old(heads)@ },
""")
    sig,body = split_function(source,"history_common_prefix")
    sig = sig.replace(" -> usize"," -> (out: usize)")
    body = replace_once(body,"    while index < a.len() && index < b.len() {","""
    while index < a.len() && index < b.len()
        invariant index <= a.len(), index <= b.len(), obeys_concrete_eq::<T>(),
            forall |i:int| 0 <= i < index ==> a@[i] == b@[i],
        decreases a.len() - index,
    {""")
    body = replace_once(body,"        if a[index] != b[index] {","""
        proof { reveal(obeys_concrete_eq); }
        if a[index] != b[index] {""")
    common = emit(sig,body,"""
    requires obeys_concrete_eq::<T>(),
    ensures out <= a@.len(), out <= b@.len(),
        forall |i:int| 0 <= i < out ==> a@[i] == b@[i],
        out < a@.len() && out < b@.len() ==> a@[out as int] != b@[out as int],
""")
    generated = PRELUDE + publish + fork + common + "\n}\n"
    qualify(args,out,manifest,save,"history-publication",generated,
            ["history_publish","history_fork_branch","history_common_prefix"],1,
            {"history_publish":("heads[branch] = id;","let _ = id;"),
             "history_fork_branch":("heads.push(target);","let _ = target;"),
             "history_common_prefix":("if a[index] != b[index] {","if a[index] == b[index] {")})


def verify_persistent_publication(args,out,manifest,save):
    source = (ROOT / PERSISTENT).read_text()
    if source.count("if !persistent_publish(") != 1:
        raise ValueError("persistent commit caller drift")
    operation = exact(source,"persistent_publish","bool","""
    requires obeys_cmp::<K>(), obeys_cmp_concrete_eq::<K>(),
        borrowed_key_ordering_matches::<K,K>(),
        obeys_cmp::<B>(), obeys_cmp_concrete_eq::<B>(),
        borrowed_key_ordering_matches::<B,B>(),
        btree_map_inv(old(objects)), btree_map_inv(old(branches)),
    ensures btree_map_inv(final(objects)), btree_map_inv(final(branches)),
        out == (!old(objects)@.dom().contains(entry.0) && old(branches)@.dom().contains(branch)),
        final(objects)@ == if out { old(objects)@.insert(entry.0,entry.1) } else { old(objects)@ },
        final(branches)@ == if out { old(branches)@.insert(branch,entry.0) } else { old(branches)@ },
        *final(charged) == if out { entry.2 } else { *old(charged) },
""")
    qualify(args,out,manifest,save,"persistent-publication",PRELUDE+operation+"\n}\n",
            ["persistent_publish"],0,
            {"persistent_publish":("branches.insert(branch, id);","let _ = branch;")})
