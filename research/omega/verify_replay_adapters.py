"""Exact source-body proofs of the actual BTreeMap recorder and Arc trie.

Only signatures, contracts, loop invariants and ghost proofs are added in the
verification translation. The standard library semantics are those of pinned
vstd; no application-specific assumed specification is introduced.
"""
import re
from pathlib import Path

import verify_production as arithmetic

ROOT = Path(__file__).resolve().parents[2]
STORE = "crates/janus-store/src/lib.rs"
VM = "crates/janus-vm/src/lib.rs"


def split_function(source, name):
    found = list(re.finditer(rf"(?m)^fn {name}(?:<|\()", source))
    if len(found) != 1:
        raise ValueError(f"source inventory drift: {name}")
    start = found[0].start()
    opening = re.search(r"(?: |\n)\{\n", source[start:])
    if opening is None:
        raise ValueError(f"source body missing: {name}")
    open_at = start + opening.start()
    end = source.index("\n}", open_at)
    signature = source[start:open_at]
    body = source[start + opening.end():end]
    if re.search(r"\b(assume|admit|axiom|external_body|trusted|unsafe|proof|spec)\b|#|!\s*\(", body):
        raise ValueError(f"unsupported production source: {name}")
    return signature, body


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"ghost anchor drift: {old}")
    return source.replace(old, new)


def emit(signature, body, contract):
    return "pub(crate) " + signature + "\n" + contract + "\n{\n" + body + "\n}\n"


def qualify(args, out, manifest, save, group, generated, targets, auxiliary, mutations):
    target = out / (group + ".rs")
    target.write_text(generated)
    expected = len(targets) + auxiliary
    ev = {"generated_sha256": arithmetic.digest(target.read_bytes()), "functions": targets,
          "auxiliary_obligations": auxiliary, "positive": "NOT_RUN", "mutations": {}}
    manifest["engines"][group] = ev
    save()
    code, log = arithmetic.verify(args.verus.resolve(), target, out / "positive.log")
    if code or not re.search(rf"verification results::\s*{expected} verified,\s*0 errors", log):
        ev["positive"] = "FAIL"
        save()
        raise SystemExit(f"{group} positive proof failed or count drift (expected {expected})")
    ev["positive"] = "PASS"
    save()
    # Mutations may violate loop invariants or intermediate checked assertions.
    # Require a genuine deductive rejection in the mutated body's own source,
    # never a syntax/type error or an unrelated verification failure.
    for name in targets:
        old, new = mutations[name]
        mutant = out / f"mutant_{name}.rs"
        start = generated.index("pub(crate) fn " + name)
        end = generated.index("\n}", start) + 2
        fragment = generated[start:end]
        body_start = fragment.index("\n{\n") + 3
        fragment = fragment[:body_start] + replace_once(fragment[body_start:], old, new)
        mutant.write_text(generated[:start] + fragment + generated[end:])
        code, log = arithmetic.verify(args.verus.resolve(), mutant, out / f"mutant_{name}.log")
        count = re.search(r"verification results::\s*(\d+) verified,\s*(\d+) errors", log)
        first_line = generated[:start].count("\n") + 1
        last_line = first_line + fragment.count("\n")
        locations = [int(x) for x in re.findall(r"-->\s+[^\n]+\.rs:(\d+):\d+", log)]
        passed = (code != 0 and count is not None and int(count[2]) > 0
                  and re.search(r"postcondition|invariant|assertion failed", log, re.I)
                  and any(first_line <= line <= last_line for line in locations)
                  and not re.search(r"error\[E\d+\]|cannot find|could not compile", log))
        ev["mutations"][name] = "REJECTED" if passed else "FAIL"
        save()
        if not passed:
            raise SystemExit(f"{group} mutation not deductively rejected: {name}")


RECORDER_SPECS = """
spec fn record_reads<K,V>(initial: Map<K,V>, written: Map<K,V>, reads: Seq<(K,V)>) -> Map<K,V>
    decreases reads.len(),
{
    if reads.len() == 0 { initial }
    else {
        let prev = record_reads(initial,written,reads.drop_last());
        let (key,value) = reads.last();
        if !written.dom().contains(key) && !prev.dom().contains(key) {
            prev.insert(key,value)
        } else { prev }
    }
}

spec fn record_writes<K,V>(initial: Map<K,V>, changes: Seq<(K,V)>) -> Map<K,V>
    decreases changes.len(),
{
    if changes.len() == 0 { initial }
    else {
        let (key,value) = changes.last();
        record_writes(initial,changes.drop_last()).insert(key,value)
    }
}
"""


def verify_recorder(args, out, manifest, save):
    source = (ROOT / VM).read_text()
    if source.count("replay_record_effects(\n                &mut segment.footprint,") != 1:
        raise ValueError("actual record caller drift")
    pred_sig, pred_body = split_function(source, "replay_external_read")
    pred_sig += " -> (out: bool)" if " -> " not in pred_sig else ""
    pred_sig = pred_sig.replace(" -> bool", " -> (out: bool)")
    pred = emit(pred_sig, pred_body, "    ensures out == (!written && !recorded),")
    sig, body = split_function(source, "replay_record_effects")
    contract = """
    requires
        obeys_cmp::<K>(), obeys_cmp_concrete_eq::<K>(),
        borrowed_key_ordering_matches::<K,K>(), obeys_clone_eq::<V>(),
        btree_map_inv(old(footprint)), btree_map_inv(old(writes)),
    ensures
        btree_map_inv(final(footprint)), btree_map_inv(final(writes)),
        final(footprint)@ == record_reads(old(footprint)@,old(writes)@,reads@),
        final(writes)@ == record_writes(old(writes)@,changes@),
"""
    body = replace_once(body, "    let mut index = 0;\n    while index < reads.len() {", """
    let ghost initial_footprint = footprint@;
    let ghost initial_writes = writes@;
    let mut index = 0;
    while index < reads.len()
        invariant
            index <= reads.len(),
            obeys_cmp::<K>(), obeys_cmp_concrete_eq::<K>(),
            borrowed_key_ordering_matches::<K,K>(), obeys_clone_eq::<V>(),
            btree_map_inv(&*footprint), btree_map_inv(&*writes),
            writes@ == initial_writes,
            footprint@ == record_reads(initial_footprint,initial_writes,reads@.take(index as int)),
        decreases reads.len() - index,
    {""")
    body = replace_once(body, "        let (key, value) = &reads[index];", """
        let ghost prior = footprint@;
        let (key, value) = &reads[index];
        proof {
            assert((*key,*value) == reads@[index as int]);
        }""")
    body = replace_once(body, "            footprint.insert(*key, copied);", """
            proof {
                assert(vstd::pervasive::cloned(*value,copied));
                assert(copied == *value);
            }
            footprint.insert(*key, copied);
            proof { assert(footprint@ == prior.insert(*key,*value)); }""")
    body = replace_once(body, "        index += 1;\n    }\n    let mut index = 0;", """
        proof {
            let extended = reads@.take(index as int + 1);
            assert(extended.drop_last() =~= reads@.take(index as int));
            assert(extended.last() == reads@[index as int]);
            reveal_with_fuel(record_reads, 2);
            assert(record_reads(initial_footprint,initial_writes,extended) ==
                if !initial_writes.dom().contains(*key) && !prior.dom().contains(*key) {
                    prior.insert(*key,*value)
                } else { prior });
            assert(footprint@ == record_reads(initial_footprint,initial_writes,extended));
        }
        index += 1;
    }
    proof { assert(reads@.take(reads@.len() as int) =~= reads@); }
    let mut index = 0;""")
    body = replace_once(body, "    while index < changes.len() {", """
    while index < changes.len()
        invariant
            index <= changes.len(),
            obeys_cmp::<K>(), obeys_cmp_concrete_eq::<K>(),
            borrowed_key_ordering_matches::<K,K>(), obeys_clone_eq::<V>(),
            btree_map_inv(&*footprint), btree_map_inv(&*writes),
            footprint@ == record_reads(initial_footprint,initial_writes,reads@),
            writes@ == record_writes(initial_writes,changes@.take(index as int)),
        decreases changes.len() - index,
    {""")
    body = replace_once(body, "        let (key, value) = &changes[index];", """
        let ghost prior = writes@;
        let (key, value) = &changes[index];
        proof { assert((*key,*value) == changes@[index as int]); }""")
    body = replace_once(body, "        writes.insert(*key, copied);\n        index += 1;\n    }", """
        proof {
            assert(vstd::pervasive::cloned(*value,copied));
            assert(copied == *value);
        }
        writes.insert(*key, copied);
        proof {
            let extended = changes@.take(index as int + 1);
            assert(extended.drop_last() =~= changes@.take(index as int));
            assert(extended.last() == changes@[index as int]);
            assert(writes@ == prior.insert(*key,*value));
            reveal_with_fuel(record_writes, 2);
            assert(record_writes(initial_writes,extended) == prior.insert(*key,*value));
            assert(writes@ == record_writes(initial_writes,extended));
        }
        index += 1;
    }
    proof { assert(changes@.take(changes@.len() as int) =~= changes@); }""")
    generated = """use std::collections::BTreeMap;
use vstd::prelude::*;
use vstd::laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq};
use vstd::pervasive::obeys_clone_eq;
use vstd::std_specs::btree::{btree_map_inv, borrowed_key_ordering_matches};
verus! {
broadcast use vstd::std_specs::btree::group_btree_axioms;
""" + RECORDER_SPECS + pred + emit(sig, body, contract) + "\n}\n"
    qualify(args, out, manifest, save, "replay-recorder", generated,
            # Two recursive spec checks, predicate, and two loop proof queries.
            ["replay_record_effects"], 5,
            {"replay_record_effects": ("writes.insert(*key, copied);", "let _ = copied;")})


TRIE_SPECS = """
spec fn trie_route(key: u32, depth: u32) -> bool {
    (((key >> ((31 - depth) as u32)) as u32) & 1u32) == 1u32
}

spec fn trie_same_suffix(a: u32, b: u32, depth: u32) -> bool {
    depth == 32 || ((a << depth) as u32) == ((b << depth) as u32)
}

proof fn trie_suffix_split(a: u32, b: u32, depth: u32)
    requires depth < 32,
    ensures trie_same_suffix(a,b,depth) ==
        (trie_route(a,depth) == trie_route(b,depth) && trie_same_suffix(a,b,((depth as int + 1) as u32))),
{
    let bit = (31 - depth) as u32;
    let next = (depth as int + 1) as u32;
    assert(bit == (31u32-depth) as u32);
    assert(next == (depth+1u32) as u32);
    assert(trie_route(a,depth) == ((((a >> bit) as u32) & 1u32) == 1u32));
    assert(trie_route(b,depth) == ((((b >> bit) as u32) & 1u32) == 1u32));
    assert(trie_same_suffix(a,b,depth) == (((a << depth) as u32) == ((b << depth) as u32)));
    if depth == 31 {
        assert(bit == 0);
        assert(next == 32);
        assert(trie_same_suffix(a,b,next));
        assert((((a << depth) as u32) == ((b << depth) as u32)) ==
            (((a & 1u32) == 1u32) == ((b & 1u32) == 1u32)))
            by(bit_vector) requires depth == 31 {}
        assert(((a >> bit) as u32) == a) by(bit_vector) requires bit == 0 {}
        assert(((b >> bit) as u32) == b) by(bit_vector) requires bit == 0 {}
        assert(trie_route(a,depth) == ((a & 1u32) == 1u32));
        assert(trie_route(b,depth) == ((b & 1u32) == 1u32));
    } else {
        assert(next < 32);
        assert(trie_same_suffix(a,b,next) == (((a << next) as u32) == ((b << next) as u32)));
        assert((((a << depth) as u32) == ((b << depth) as u32)) ==
            ((((((a >> bit) as u32) & 1u32) == 1u32) ==
              ((((b >> bit) as u32) & 1u32) == 1u32)) &&
             (((a << next) as u32) == ((b << next) as u32))))
            by(bit_vector) requires depth < 31, bit == (31u32-depth) as u32,
                next == (depth+1u32) as u32 {}
    }
}

spec fn trie_wf<T>(root: Link<T>, depth: u32) -> bool
    decreases 32int - depth as int,
{
    if depth > 32 { false }
    else {
        match root {
            None => true,
            Some(node) => match *node {
                Node::Leaf(_) => depth == 32,
                Node::Branch(a,b) => depth < 32 && (a.is_some() || b.is_some())
                    && trie_wf(a,((depth as int + 1) as u32)) && trie_wf(b,((depth as int + 1) as u32)),
            },
        }
    }
}

spec fn trie_read<T>(root: Link<T>, key: u32, depth: u32) -> Option<T>
    decreases 32int - depth as int,
{
    match root {
        None => None,
        Some(node) => match *node {
            Node::Leaf(v) if depth == 32 => Some(v),
            Node::Branch(a,b) if depth < 32 =>
                trie_read(if trie_route(key,depth) { b } else { a },key,((depth as int + 1) as u32)),
            _ => None,
        },
    }
}

spec fn borrowed_payload<T>(value: Option<&T>) -> Option<T> {
    match value { Some(v) => Some(*v), None => None }
}
"""


ROOT_VIEWS = """
spec fn dense_at<T>(values:Seq<T>,query:u32) -> Option<T> {
    if (query as int) < values.len() { Some(values[query as int]) } else { None }
}

spec fn trie_sequence_view<T>(root:Link<T>,values:Seq<T>) -> bool {
    trie_wf(root,0) && values.len() <= u32::MAX as int
    && forall |q:u32| #[trigger] trie_read(root,q,0) == dense_at(values,q)
}

spec fn trie_root_map<T>(root:Link<T>) -> Map<u32,T> {
    Map::new(Set::<u32>::from_finite_type(|q:u32| trie_read(root,q,0).is_some()),
             |q:u32| trie_read(root,q,0).unwrap())
}

spec fn root_map_at<T>(m:Map<u32,T>,query:u32) -> Option<T> {
    if m.dom().contains(query) { Some(m[query]) } else { None }
}

proof fn trie_root_map_lookup<T>(root:Link<T>,query:u32)
    ensures root_map_at(trie_root_map(root),query)==trie_read(root,query,0),
{
    <u32 as vstd::set_lib::FiniteFull>::full_properties();
    assert(Set::<u32>::full().is_some());
    vstd::set::lemma_set_new(|q:u32| true,query);
    vstd::set::lemma_set_filter(Set::<u32>::full().unwrap(),
        |q:u32| trie_read(root,q,0).is_some(),query);
    assert(trie_root_map(root).dom().contains(query)==trie_read(root,query,0).is_some());
    if trie_read(root,query,0).is_some() {} else {}
}

proof fn trie_root_map_update<T>(old:Link<T>,new:Link<T>,key:u32,value:Option<T>)
    requires forall |q:u32| #[trigger] trie_read(new,q,0)==
        if q==key { value } else { trie_read(old,q,0) },
    ensures trie_root_map(new) =~=
        match value { Some(v) => trie_root_map(old).insert(key,v),
                      None => trie_root_map(old).remove(key) },
{
    let before=trie_root_map(old);
    let after=trie_root_map(new);
    let expected=match value { Some(v) => before.insert(key,v),None => before.remove(key) };
    assert forall |q:u32| #[trigger] after.dom().contains(q)==expected.dom().contains(q) by {
        trie_root_map_lookup(old,q);
        trie_root_map_lookup(new,q);
        if q==key { match value { Some(_) => {},None => {} } } else {}
    }
    assert forall |q:u32| #[trigger] after.dom().contains(q) implies after[q]==expected[q] by {
        trie_root_map_lookup(old,q);
        trie_root_map_lookup(new,q);
        if q==key { match value { Some(_) => {},None => {} } } else {}
    }
    assert(after =~= expected);
}

spec fn sparse_entry_fold<T>(entries:Seq<(u32,&T)>) -> Map<u32,T>
    decreases entries.len(),
{
    if entries.len()==0 { Map::empty() }
    else { sparse_entry_fold(entries.drop_last()).insert(entries.last().0,*entries.last().1) }
}
"""


# Proof harness only. A chronological Vec is the reverse of the newest-first
# log in Janus.Simulation.lookup. None is a tombstone, including when a
# matching older binding is present. No assumptions about key uniqueness.
OVERLAY_REFINEMENT = """
spec fn overlay_at<T>(base:Link<T>, log:Seq<(u32,Option<T>)>, q:u32) -> Option<T>
    decreases log.len(),
{
    if log.len()==0 { trie_read(base,q,0) }
    else if log.last().0==q { log.last().1 }
    else { overlay_at(base,log.drop_last(),q) }
}

fn refine_updates<T:Eq>(root:&mut Link<T>, mut log:Vec<(u32,Option<T>)>)
    requires trie_wf(*old(root),0), obeys_concrete_eq::<T>(),
    ensures trie_wf(*final(root),0),
        forall |q:u32| #[trigger] trie_read(*final(root),q,0)==overlay_at(*old(root),log@,q),
    decreases log.len(),
{
    let ghost before = *root;
    let ghost entries = log@;
    if log.len()>0 {
        let (key,value) = log.pop().unwrap();
        proof {
            assert(log@ =~= entries.drop_last());
            assert((key,value)==entries.last());
        }
        refine_updates(root,log);
        let ghost prior = *root;
        trie_update(root,key,value);
        proof {
            assert forall |q:u32| #[trigger] trie_read(*root,q,0)==overlay_at(before,entries,q) by {
                reveal_with_fuel(overlay_at,2);
                assert(trie_read(prior,q,0)==overlay_at(before,entries.drop_last(),q));
                if key==q {} else {}
            }
        }
    } else {
        proof {
            assert forall |q:u32| #[trigger] trie_read(*root,q,0)==overlay_at(before,entries,q) by {
                reveal_with_fuel(overlay_at,1);
            }
        }
    }
}

fn detached_overlay<T:Eq>(base:&Link<T>, log:Vec<(u32,Option<T>)>, query:u32)
    -> (result:Link<T>)
    requires trie_wf(*base,0), obeys_concrete_eq::<T>(),
    ensures trie_wf(result,0),
        forall |q:u32| #[trigger] trie_read(result,q,0)==overlay_at(*base,log@,q),
        root_map_at(trie_root_map(result),query)==overlay_at(*base,log@,query),
{
    let mut root = trie_clone_link(base);
    refine_updates(&mut root,log);
    let observed = trie_lookup(&root,query,0);
    proof {
        assert(borrowed_payload(observed)==overlay_at(*base,log@,query));
        trie_root_map_lookup(root,query);
    }
    root
}
"""

def verify_trie(args, out, manifest, save):
    source = (ROOT / STORE).read_text()
    for token in ("trie_lookup(&self.root, key, 0).cloned()",
                  "trie_update(&mut self.root, key, value)",
                  "patch_cell(&mut self.root, bytes, key, value, previous, payload)",
                  "trie_patch_dense(&mut self.root, bytes, length, key, value, previous, payload)",
                  "trie_build_dense(&s.registers)", "trie_build_dense(&s.output)",
                  "root: trie_build_sparse(&entries)"):
        if source.count(token) != 1:
            raise ValueError(f"actual trie caller drift: {token}")
    start = source.index("type Link<T> =")
    end = source.index("#[derive(Clone)]\nstruct Trie", start)
    declaration = source[start:end]
    if declaration != "type Link<T> = Option<Arc<Node<T>>>;\nenum Node<T> {\n    Branch(Link<T>, Link<T>),\n    Leaf(T),\n}\n":
        raise ValueError("actual trie representation drift")
    # Use the same checked branch routing body and bit-vector identity.
    sig, body = split_function(source, "branch_right")
    sig = sig.replace(" -> bool", " -> (out: bool)")
    body = """    proof {
        assert((((key & ((1u32 << bit) as u32)) as u32) != 0)
            == ((((key >> bit) as u32) & 1u32) == 1u32)) by(bit_vector)
            requires bit < 32 { }
    }
""" + body
    branch = emit(sig, body, """    requires bit < 32,
    ensures out == (((key >> bit) as u32 & 1u32) == 1u32),""")
    sig, body = split_function(source, "trie_lookup")
    sig = sig.replace(" -> Option<&T>", " -> (out: Option<&T>)")
    lookup = emit(sig, body, """
    requires depth <= 32,
    ensures borrowed_payload(out) == trie_read(*root,key,depth),
    decreases 32int - depth as int,
""")
    sig, body = split_function(source, "trie_clone_link")
    sig = sig.replace(" -> Link<T>", " -> (out: Link<T>)")
    clone_link = emit(sig, body, "    ensures out == *root,")
    sig, body = split_function(source, "trie_change")
    sig = sig.replace(" -> (Link<T>, usize)", " -> (out: (Link<T>, usize))")
    body = replace_once(body, "        return match value {", """
        let result = match value {""")
    body = replace_once(body, "            None => (None, 0),\n        };\n    }", """
            None => (None, 0),
        };
        proof {
            reveal_with_fuel(trie_wf, 2);
            reveal_with_fuel(trie_read, 2);
            assert(trie_wf(result.0,depth));
            assert forall |query: u32| #[trigger] trie_read(result.0,query,depth) == value by {}
        }
        return result;
    }""")
    body = replace_once(body, "    let right = branch_right(key, 31 - depth);", """
    proof {
        assert(trie_wf(*a,((depth as int + 1) as u32)));
        assert(trie_wf(*b,((depth as int + 1) as u32)));
    }
    let right = branch_right(key, 31 - depth);""")
    body = replace_once(body, "    if left.is_none() && sibling.is_none() {", """
    let ghost new_left = left;
    let ghost new_right = sibling;
    let result = if left.is_none() && sibling.is_none() {""")
    if not body.endswith("    }"):
        raise ValueError("trie return anchor drift")
    body = body[:-5] + """    };
    proof {
        reveal_with_fuel(trie_wf, 2);
        reveal_with_fuel(trie_read, 2);
        assert(trie_wf(result.0,depth));
        assert forall |query: u32| #[trigger] trie_read(result.0,query,depth) ==
            (if trie_same_suffix(key,query,depth) { value } else { trie_read(*root,query,depth) }) by {
            trie_suffix_split(key,query,depth);
            assert(trie_read(result.0,query,depth) ==
                trie_read(if trie_route(query,depth) { new_right } else { new_left },query,((depth as int + 1) as u32)));
            assert(trie_read(*root,query,depth) ==
                trie_read(if trie_route(query,depth) { *b } else { *a },query,((depth as int + 1) as u32)));
            if trie_route(query,depth) {
                if right {
                    assert(trie_read(new_right,query,((depth as int + 1) as u32)) ==
                        if trie_same_suffix(key,query,((depth as int + 1) as u32)) { value } else { trie_read(*b,query,((depth as int + 1) as u32)) });
                } else { assert(new_right == *b); }
            } else {
                if !right {
                    assert(trie_read(new_left,query,((depth as int + 1) as u32)) ==
                        if trie_same_suffix(key,query,((depth as int + 1) as u32)) { value } else { trie_read(*a,query,((depth as int + 1) as u32)) });
                } else { assert(new_left == *a); }
            }
        }
    }
    result"""
    change = emit(sig, body, """
    requires depth <= 32, trie_wf(*root,depth),
    ensures
        trie_wf(out.0,depth),
        out.1 <= (33 - depth) as usize,
        forall |query: u32| #[trigger] trie_read(out.0,query,depth) ==
            (if trie_same_suffix(key,query,depth) { value } else { trie_read(*root,query,depth) }),
    decreases 32int - depth as int,
""")
    sig, body = split_function(source, "trie_replace_root")
    sig = sig.replace(" -> usize", " -> (out: usize)")
    body = replace_once(body, "    let (next, allocated) = trie_change(root, key, value, 0);", """
    let ghost original = *root;
    let (next, allocated) = trie_change(root, key, value, 0);
    proof {
        assert forall |query: u32| #[trigger] trie_read(next,query,0) ==
            (if key == query { value } else { trie_read(original,query,0) }) by {
            assert(((key << 0u32) as u32) == key) by(bit_vector);
            assert(((query << 0u32) as u32) == query) by(bit_vector);
            assert(trie_same_suffix(key,query,0) == (key == query));
        }
    }""")
    publish = emit(sig, body, """
    requires trie_wf(*old(root),0),
    ensures trie_wf(*final(root),0), out <= 33,
        forall |query: u32| #[trigger] trie_read(*final(root),query,0) ==
            (if query == key { value } else { trie_read(*old(root),query,0) }),
""")
    sig, body = split_function(source, "trie_update")
    sig = sig.replace(" -> (bool, usize)", " -> (out: (bool, usize))")
    body = "    proof { reveal(obeys_concrete_eq); }\n" + body
    body = replace_once(body, "    if unchanged {", """
    proof {
        assert(unchanged == (trie_read(*root,key,0) == value));
    }
    if unchanged {""")
    update = emit(sig, body, """
    requires trie_wf(*old(root),0), obeys_concrete_eq::<T>(),
    ensures trie_wf(*final(root),0), out.1 <= 33,
        out.0 == (trie_read(*old(root),key,0) != value),
        !out.0 ==> (*final(root) == *old(root) && out.1 == 0),
        forall |query: u32| #[trigger] trie_read(*final(root),query,0) ==
            (if query == key { value } else { trie_read(*old(root),query,0) }),
""")
    sig, body = split_function(source, "patch_payload")
    sig = sig.replace(" -> Option<usize>", " -> (out: Option<usize>)")
    payload = emit(sig, body, """
    ensures out == (
        if previous > bytes || bytes as int - previous as int + replacement as int > usize::MAX as int {
            None
        } else { Some((bytes as int - previous as int + replacement as int) as usize) }),
""")
    sig, body = split_function(source, "patch_cell")
    sig = sig.replace(" -> Option<(bool, usize)>", " -> (out: Option<(bool, usize)>)")
    body = replace_once(body, "    let next = patch_payload(*bytes, previous, replacement)?;", """
    let ghost before = *root;
    let next = patch_payload(*bytes, previous, replacement)?;""")
    body = replace_once(body, "    *bytes = next;", """
    *bytes = next;
    proof {
        assert forall |q:u32| #[trigger] trie_read(*root,q,0)==
            (if q==key { value } else { trie_read(before,q,0) }) by {};
        trie_root_map_update(before,*root,key,value);
    }""")
    patch = emit(sig, body, """
    requires trie_wf(*old(root),0), obeys_concrete_eq::<T>(),
    ensures
        out.is_none() == (previous > *old(bytes)
            || *old(bytes) as int - previous as int + replacement as int > usize::MAX as int),
        out.is_none() ==> (*final(root) == *old(root) && *final(bytes) == *old(bytes)),
        out.is_some() ==> (
            trie_wf(*final(root),0)
            && *final(bytes) as int == *old(bytes) as int - previous as int + replacement as int
            && out.unwrap().1 <= 33
            && out.unwrap().0 == (trie_read(*old(root),key,0) != value)
            && trie_root_map(*final(root)) ==
                (match value { Some(v) => trie_root_map(*old(root)).insert(key,v),
                               None => trie_root_map(*old(root)).remove(key) })
            && forall |query: u32| #[trigger] trie_read(*final(root),query,0) ==
                (if query == key { value } else { trie_read(*old(root),query,0) })),
""")

    # Construct and patch actual dense/sparse roots using the already
    # verified per-key publication contract. No abstract storage callbacks.
    sig, body = split_function(source, "trie_build_dense")
    sig = sig.replace(" -> Link<T>", " -> (out: Link<T>)")
    body = replace_once(body, "    while index < values.len() {", """
    proof {
        assert(values@.take(0) =~= Seq::<T>::empty());
        assert(trie_sequence_view(root,values@.take(0)));
    }
    while index < values.len()
        invariant index <= values.len(), values@.len() <= u32::MAX as int,
            obeys_concrete_eq::<T>(), obeys_clone_eq::<T>(),
            trie_sequence_view(root,values@.take(index as int)),
        decreases values.len() - index,
    {""")
    body = replace_once(body, "        let copied = values[index].clone();", """
        let ghost prior = root;
        let copied = values[index].clone();
        proof {
            assert(vstd::pervasive::cloned(values@[index as int],copied));
            assert(copied == values@[index as int]);
            assert(index as u32 as int == index as int);
        }""")
    body = replace_once(body, "        index += 1;", """
        proof {
            let extended=values@.take(index as int+1);
            assert forall |q:u32| #[trigger] trie_read(root,q,0)==dense_at(extended,q) by {
                assert(trie_read(prior,q,0)==dense_at(values@.take(index as int),q));
                if q==index as u32 {} else if (q as int)<index as int {} else {}
            }
            assert(trie_sequence_view(root,extended));
        }
        index += 1;""")
    body = replace_once(body, "    root", """
    proof { assert(values@.take(values@.len() as int) =~= values@); }
    root""")
    build_dense = emit(sig,body,"""
    requires values@.len() <= u32::MAX as int, obeys_concrete_eq::<T>(), obeys_clone_eq::<T>(),
    ensures trie_sequence_view(out,values@),
""")
    sig, body = split_function(source, "trie_build_sparse")
    sig = sig.replace(" -> Link<T>", " -> (out: Link<T>)")
    body = replace_once(body, "    while index < entries.len() {", """
    proof {
        assert forall |q:u32| !(#[trigger] trie_root_map(root).dom().contains(q)) by {
            trie_root_map_lookup(root,q);
        }
        assert(trie_root_map(root) =~= Map::<u32,T>::empty());
        assert(entries@.take(0) =~= Seq::<(u32,&T)>::empty());
    }
    while index < entries.len()
        invariant index <= entries.len(), trie_wf(root,0),
            obeys_concrete_eq::<T>(), obeys_clone_eq::<T>(),
            trie_root_map(root) == sparse_entry_fold(entries@.take(index as int)),
        decreases entries.len() - index,
    {""")
    body = replace_once(body, "        let (key, value) = entries[index];", """
        let ghost prior = root;
        let ghost extended = entries@.take(index as int+1);
        let (key, value) = entries[index];
        proof {
            assert((key,value)==entries@[index as int]);
            assert(extended.drop_last() =~= entries@.take(index as int));
            assert(extended.last()==entries@[index as int]);
        }""")
    body = replace_once(body, "        let copied = value.clone();", """
        let copied = value.clone();
        proof {
            assert(vstd::pervasive::cloned(*value,copied));
            assert(copied==*value);
        }""")
    body = replace_once(body, "        index += 1;", """
        proof {
            // Check the concrete publication relation at the caller before
            // invoking the abstract map refinement. Deleting the executable
            // update must violate this assertion, not only a callee premise.
            assert forall |q:u32| #[trigger] trie_read(root,q,0)==
                (if q==key { Some(copied) } else { trie_read(prior,q,0) }) by {};
            trie_root_map_update(prior,root,key,Some(copied));
            reveal_with_fuel(sparse_entry_fold,2);
            assert(trie_root_map(root)==sparse_entry_fold(extended));
        }
        index += 1;""")
    body = replace_once(body, "    root", """
    proof { assert(entries@.take(entries@.len() as int) =~= entries@); }
    root""")
    build_sparse = emit(sig,body,"""
    requires obeys_concrete_eq::<T>(), obeys_clone_eq::<T>(),
    ensures trie_wf(out,0), trie_root_map(out)==sparse_entry_fold(entries@),
""")
    sig, body = split_function(source,"trie_patch_dense")
    sig = sig.replace(" -> Option<(bool, usize)>"," -> (out: Option<(bool, usize)>)")
    sig = replace_once(sig,"    replacement: usize,","    replacement: usize,\n    Ghost(entry): Ghost<Seq<T>>,")
    body = replace_once(body, "    patch_cell(root, bytes, key, Some(value), previous, replacement)", """
    let ghost prior = *root;
    let result=patch_cell(root, bytes, key, Some(value), previous, replacement);
    proof {
        if result.is_some() {
            let next=if key==length { entry.push(value) } else { entry.update(key as int,value) };
            assert forall |q:u32| #[trigger] trie_read(*root,q,0)==dense_at(next,q) by {
                assert(trie_read(prior,q,0)==dense_at(entry,q));
                if q==key {} else if (q as int)<entry.len() {} else {}
            }
            assert(trie_sequence_view(*root,next));
        }
    }
    result""")
    dense_patch = emit(sig,body,"""
    requires obeys_concrete_eq::<T>(), trie_sequence_view(*old(root),entry),
        length as int==entry.len(),
    ensures
        out.is_none() == (key>length || (key==length && length==u32::MAX)
            || previous>*old(bytes)
            || *old(bytes) as int-previous as int+replacement as int>usize::MAX as int),
        out.is_none() ==> (*final(root)==*old(root) && *final(bytes)==*old(bytes)),
        out.is_some() ==> (
            trie_sequence_view(*final(root),
                if key==length { entry.push(value) } else { entry.update(key as int,value) })
            && *final(bytes) as int==*old(bytes) as int-previous as int+replacement as int
            && out.unwrap().1<=33),
""")
    generated = ("use std::sync::Arc;\nuse vstd::prelude::*;\n"
                 "use vstd::pervasive::obeys_clone_eq;\n"
                 "use vstd::laws_eq::obeys_concrete_eq;\nverus! {\n"
                 + declaration + TRIE_SPECS + ROOT_VIEWS + branch + lookup + clone_link + change + publish
                 + update + payload + patch + build_dense + build_sparse + dense_patch + OVERLAY_REFINEMENT + "\n}\n")
    qualify(args, out, manifest, save, "trie-structural", generated,
            ["trie_lookup", "trie_clone_link", "trie_change", "trie_replace_root",
             "trie_update", "patch_cell", "trie_build_dense", "trie_build_sparse", "trie_patch_dense"], 20,
            {"trie_lookup": ("trie_lookup(left, key, depth + 1)", "trie_lookup(right, key, depth + 1)"),
             "trie_clone_link": ("Some(Arc::clone(node))", "None"),
             "trie_change": ("let (left, sibling, allocated) = if !right {",
                             "let (left, sibling, allocated) = if right {"),
             "trie_replace_root": ("*root = next;", "let _ = next;"),
             "trie_update": ("(None, None) => true,", "(None, None) => false,"),
             "patch_cell": ("*bytes = next;", "let _ = next;"),
             "trie_build_dense": ("trie_update(&mut root, index as u32, Some(copied));", "let _ = copied;"),
             "trie_build_sparse": ("trie_update(&mut root, key, Some(copied));", "let _ = copied;"),
             "trie_patch_dense": ("patch_cell(root, bytes, key, Some(value), previous, replacement)",
                                  "patch_cell(root, bytes, key, None, previous, replacement)")})
    # Exercise the new adapter itself. Do not count this proof harness as
    # another production body. A deletion remains legal, but dropping a
    # nonempty write must violate last-write-wins at its key.
    mutant = out / "overlay_drop_value.rs"
    harness = replace_once(OVERLAY_REFINEMENT, "trie_update(root,key,value);",
                           "trie_update(root,key,None);")
    mutant.write_text(replace_once(generated, OVERLAY_REFINEMENT, harness))
    code, log = arithmetic.verify(args.verus.resolve(), mutant, out / "overlay_drop_value.log")
    start = generated.index("fn refine_updates<T:")
    end = generated.index("fn detached_overlay<T:", start)
    first = generated[:start].count("\n") + 1
    last = generated[:end].count("\n")
    lines = re.findall(r"-->\s+[^\n]*overlay_drop_value\.rs:(\d+):\d+", log)
    rejected = (code != 0 and re.search(r"verification results::\s*\d+ verified,\s*[1-9]\d* errors", log)
                and re.search(r"postcondition|assertion failed", log, re.I)
                and not re.search(r"error\[E\d+\]|cannot find|could not compile", log)
                and any(first <= int(line) <= last for line in lines))
    manifest["engines"]["trie-structural"]["overlay_drop_value"] = "REJECTED" if rejected else "FAIL"
    save()
    if not rejected:
        raise SystemExit("overlay correspondence mutation was not deductively rejected")


RECORDER_BRIDGE = """
spec fn tagged_reads<K,V>(reads: Seq<(K,V)>) -> Seq<(K,bool,V)> {
    reads.map_values(|e:(K,V)| (e.0,false,e.1))
}

spec fn tagged_writes<K,V>(writes: Seq<(K,V)>) -> Seq<(K,bool,V)> {
    writes.map_values(|e:(K,V)| (e.0,true,e.1))
}

proof fn recorder_reads_bridge<K,V>(prefix: Seq<(K,bool,V)>, reads: Seq<(K,V)>)
    ensures replay_summary(prefix + tagged_reads(reads)) ==
        (record_reads(replay_summary(prefix).0,replay_summary(prefix).1,reads),
         replay_summary(prefix).1),
    decreases reads.len(),
{
    let tagged = tagged_reads(reads);
    if reads.len() == 0 {
        assert(tagged.len() == 0);
        assert(prefix + tagged =~= prefix);
    } else {
        let prior = reads.drop_last();
        recorder_reads_bridge(prefix,prior);
        let full = prefix + tagged;
        let prev = prefix + tagged_reads(prior);
        assert(full.drop_last().len() == prev.len());
        assert forall |i:int| 0 <= i < prev.len() implies full.drop_last()[i] == prev[i] by {
            if i < prefix.len() {} else {}
        }
        assert(full.drop_last() =~= prev);
        assert(full.last() == (reads.last().0,false,reads.last().1));
        reveal_with_fuel(replay_summary,2);
        reveal_with_fuel(record_reads,2);
    }
}

proof fn recorder_writes_bridge<K,V>(prefix: Seq<(K,bool,V)>, writes: Seq<(K,V)>)
    ensures replay_summary(prefix + tagged_writes(writes)) ==
        (replay_summary(prefix).0,record_writes(replay_summary(prefix).1,writes)),
    decreases writes.len(),
{
    let tagged = tagged_writes(writes);
    if writes.len() == 0 {
        assert(tagged.len() == 0);
        assert(prefix + tagged =~= prefix);
    } else {
        let prior = writes.drop_last();
        recorder_writes_bridge(prefix,prior);
        let full = prefix + tagged;
        let prev = prefix + tagged_writes(prior);
        assert(full.drop_last().len() == prev.len());
        assert forall |i:int| 0 <= i < prev.len() implies full.drop_last()[i] == prev[i] by {
            if i < prefix.len() {} else {}
        }
        assert(full.drop_last() =~= prev);
        assert(full.last() == (writes.last().0,true,writes.last().1));
        reveal_with_fuel(replay_summary,2);
        reveal_with_fuel(record_writes,2);
    }
}

proof fn recorder_template_bridge<K,V>(
    prefix: Seq<(K,bool,V)>, reads: Seq<(K,V)>, writes: Seq<(K,V)>,
)
    ensures replay_summary((prefix + tagged_reads(reads)) + tagged_writes(writes)) ==
        (record_reads(replay_summary(prefix).0,replay_summary(prefix).1,reads),
         record_writes(replay_summary(prefix).1,writes)),
{
    recorder_reads_bridge(prefix,reads);
    recorder_writes_bridge(prefix + tagged_reads(reads),writes);
}
"""


def verify_recorder_bridge(args, out, manifest, save, summary_specs):
    generated = ("use vstd::prelude::*;\nverus! {\n"
                 + RECORDER_SPECS + summary_specs + RECORDER_BRIDGE + "\n}\n")
    target = out / "recorder_bridge.rs"
    target.write_text(generated)
    proofs = ["recorder_reads_bridge","recorder_writes_bridge","recorder_template_bridge"]
    ev = {"generated_sha256": arithmetic.digest(target.read_bytes()), "functions": [],
          "positive": "NOT_RUN", "mutations": {}, "proofs": proofs,
          "auxiliary_obligations": 3,
          "scope": "exact mathematical linkage of recorder loop contracts to trace summary"}
    manifest["engines"]["recorder-bridge"] = ev
    save()
    code, log = arithmetic.verify(args.verus.resolve(), target, out / "positive.log")
    if code or not re.search(r"verification results::\s*6 verified,\s*0 errors", log):
        ev["positive"] = "FAIL"
        save()
        raise SystemExit("recorder bridge proof failed or count drift (expected 6)")
    ev["positive"] = "PASS"
    save()


MATERIALIZATION_SPECS = """
spec fn dense_values<T>(root: Link<T>, depth: u32) -> Seq<T>
    decreases 32int - depth as int,
{
    match root {
        None => Seq::empty(),
        Some(node) => match *node {
            Node::Leaf(value) if depth == 32 => seq![value],
            Node::Branch(a,b) if depth < 32 =>
                dense_values(a,((depth as int + 1) as u32)) +
                dense_values(b,((depth as int + 1) as u32)),
            _ => Seq::empty(),
        },
    }
}

spec fn sparse_overlay<T>(root: Link<T>, prefix: u32, depth: u32, initial: Map<u32,T>) -> Map<u32,T>
    decreases 32int - depth as int,
{
    match root {
        None => initial,
        Some(node) => match *node {
            Node::Leaf(value) if depth == 32 => initial.insert(prefix,value),
            Node::Branch(a,b) if depth < 32 =>
                sparse_overlay(b, (prefix | (1u32 << ((31 - depth) as u32))) as u32,
                    ((depth as int + 1) as u32),
                    sparse_overlay(a,prefix,((depth as int + 1) as u32),initial)),
            _ => initial,
        },
    }
}
"""


SPARSE_REFINEMENT = """
spec fn remaining_mask(depth:u32) -> u32 {
    if depth==32 { 0u32 } else { (u32::MAX >> depth) as u32 }
}
spec fn canonical_prefix(prefix:u32,depth:u32) -> bool {
    (prefix & remaining_mask(depth)) as u32 == 0u32
}
spec fn has_prefix(prefix:u32,query:u32,depth:u32) -> bool {
    (query & !remaining_mask(depth)) as u32 == prefix
}
spec fn sparse_at<T>(m:Map<u32,T>,query:u32) -> Option<T> {
    if m.dom().contains(query) { Some(m[query]) } else { None }
}

proof fn sparse_child_partition(prefix:u32,query:u32,depth:u32)
    requires depth<32, canonical_prefix(prefix,depth),
    ensures
        canonical_prefix(prefix,((depth as int+1) as u32)),
        canonical_prefix((prefix | (1u32 << ((31-depth) as u32))) as u32,
                         ((depth as int+1) as u32)),
        has_prefix(prefix,query,((depth as int+1) as u32)) ==
            (has_prefix(prefix,query,depth) && !trie_route(query,depth)),
        has_prefix((prefix | (1u32 << ((31-depth) as u32))) as u32,
                   query,((depth as int+1) as u32)) ==
            (has_prefix(prefix,query,depth) && trie_route(query,depth)),
{
    let next=(depth as int+1) as u32;
    let bit=(31-depth) as u32;
    let flag=(1u32 << bit) as u32;
    let mask=remaining_mask(depth);
    let tail=remaining_mask(next);
    assert(next==(depth+1u32) as u32);
    assert(bit==(31u32-depth) as u32);
    assert(mask==(u32::MAX >> depth) as u32);
    if depth==31 {
        assert(tail==0u32);
        assert(bit==0u32);
        assert(flag==1u32 && mask==1u32
            && mask==(tail | flag) as u32 && (tail & flag) as u32==0u32)
            by(bit_vector) requires bit==0u32, depth==31, tail==0u32,
                flag==(1u32 << bit) as u32, mask==(u32::MAX >> depth) as u32 {}
    } else {
        assert(next<32);
        assert(tail==(u32::MAX >> next) as u32);
        assert(mask==(tail | flag) as u32 && (tail & flag) as u32==0u32)
            by(bit_vector) requires depth<31, next==(depth+1u32) as u32,
                bit==(31u32-depth) as u32, mask==(u32::MAX >> depth) as u32,
                tail==(u32::MAX >> next) as u32, flag==(1u32 << bit) as u32 {}
    }
    assert(mask==(tail | flag) as u32 && (tail & flag) as u32==0u32);
    assert((prefix & mask) as u32==0u32);
    assert((prefix & tail) as u32==0u32 && ((prefix | flag) & tail) as u32==0u32)
        by(bit_vector) requires mask==(tail | flag) as u32,
            (tail & flag) as u32==0u32, (prefix & mask) as u32==0u32 {}
    assert(trie_route(query,depth) == ((((query >> bit) as u32) & 1u32)==1u32));
    assert(((((query >> bit) as u32) & 1u32)==1u32) == ((query & flag) as u32!=0u32))
        by(bit_vector) requires bit<32, flag==(1u32 << bit) as u32 {}
    assert(flag!=0u32 && ((query & flag) as u32==0u32 || (query & flag) as u32==flag))
        by(bit_vector) requires bit<32, flag==(1u32 << bit) as u32 {}
    assert(((query & !tail) as u32==prefix) ==
           ((query & !mask) as u32==prefix && (query & flag) as u32==0u32))
        by(bit_vector) requires mask==(tail | flag) as u32,
            (tail & flag) as u32==0u32, (prefix & mask) as u32==0u32 {}
    assert(((query & !tail) as u32==(prefix | flag) as u32) ==
           ((query & !mask) as u32==prefix && (query & flag) as u32!=0u32))
        by(bit_vector) requires mask==(tail | flag) as u32,
            (tail & flag) as u32==0u32, (prefix & mask) as u32==0u32,
            flag!=0u32, (query & flag) as u32==0u32 || (query & flag) as u32==flag {}
}

proof fn sparse_traversal_lookup<T>(
    root:Link<T>,prefix:u32,depth:u32,initial:Map<u32,T>,query:u32,
)
    requires depth<=32, trie_wf(root,depth), canonical_prefix(prefix,depth),
    ensures sparse_at(sparse_overlay(root,prefix,depth,initial),query) ==
        if has_prefix(prefix,query,depth) {
            match trie_read(root,query,depth) {
                Some(value) => Some(value),
                None => sparse_at(initial,query),
            }
        } else { sparse_at(initial,query) },
    decreases 32int-depth as int,
{
    reveal_with_fuel(trie_wf,2);
    reveal_with_fuel(trie_read,2);
    reveal_with_fuel(sparse_overlay,2);
    match root {
        None => {},
        Some(node) => match *node {
            Node::Leaf(value) => {
                assert(depth==32);
                assert(remaining_mask(depth)==0u32);
                assert((query & !0u32) as u32==query) by(bit_vector);
                assert(has_prefix(prefix,query,depth)==(query==prefix));
                if query==prefix {} else {}
            },
            Node::Branch(a,b) => {
                assert(depth<32);
                let next=(depth as int+1) as u32;
                let right=(prefix | (1u32 << ((31-depth) as u32))) as u32;
                sparse_child_partition(prefix,query,depth);
                sparse_traversal_lookup(a,prefix,next,initial,query);
                let left=sparse_overlay(a,prefix,next,initial);
                sparse_traversal_lookup(b,right,next,left,query);
                if has_prefix(prefix,query,depth) {
                    if trie_route(query,depth) {} else {}
                } else {}
            },
        },
    }
}

// This is the root-level representation relation used by the actual
// sparse traversal contract. An empty initial map contributes no cells.
proof fn sparse_root_abstraction<T>(root:Link<T>,query:u32)
    requires trie_wf(root,0),
    ensures sparse_at(sparse_overlay(root,0,0,Map::empty()),query) ==
        trie_read(root,query,0),
{
    assert((u32::MAX >> 0u32) as u32==u32::MAX
        && (query & !u32::MAX) as u32==0u32
        && (0u32 & u32::MAX) as u32==0u32) by(bit_vector);
    assert(remaining_mask(0)==u32::MAX);
    assert(canonical_prefix(0,0));
    assert(has_prefix(0,query,0));
    sparse_traversal_lookup(root,0,0,Map::empty(),query);
}
spec fn dense_index(query:u32,depth:u32) -> int {
    ((query & remaining_mask(depth)) as u32) as int
}
spec fn dense_span(depth:u32) -> int {
    remaining_mask(depth) as int + 1
}
spec fn dense_domain<T>(root:Link<T>,prefix:u32,depth:u32,n:int) -> bool {
    forall |q:u32| has_prefix(prefix,q,depth) ==>
        #[trigger] trie_read(root,q,depth).is_some() == (dense_index(q,depth)<n)
}

proof fn dense_bit_index(query:u32,depth:u32)
    requires depth<32,
    ensures
        dense_span(depth) == 2*dense_span(((depth as int+1) as u32)),
        0 <= dense_index(query,((depth as int+1) as u32))
            < dense_span(((depth as int+1) as u32)),
        dense_index(query,depth) ==
            dense_index(query,((depth as int+1) as u32)) +
            if trie_route(query,depth) { dense_span(((depth as int+1) as u32)) } else { 0 },
{
    let next=(depth as int+1) as u32;
    let bit=(31-depth) as u32;
    let mask=remaining_mask(depth);
    let tail=remaining_mask(next);
    let flag=(1u32 << bit) as u32;
    assert(next==(depth+1u32) as u32);
    assert(bit==(31u32-depth) as u32);
    assert(mask==(u32::MAX >> depth) as u32);
    if depth==31 {
        assert(bit==0u32);
        assert(tail==0u32);
        assert(flag==1u32 && mask==1u32
            && mask==(tail | flag) as u32 && (tail & flag) as u32==0u32)
            by(bit_vector) requires bit==0u32, depth==31, tail==0u32,
                flag==(1u32 << bit) as u32, mask==(u32::MAX >> depth) as u32 {}
    } else {
        assert(next<32);
        assert(tail==(u32::MAX >> next) as u32);
        assert(mask==(tail | flag) as u32 && (tail & flag) as u32==0u32
            && flag as u64==tail as u64+1u64)
            by(bit_vector) requires depth<31, next==(depth+1u32) as u32,
                bit==(31u32-depth) as u32, mask==(u32::MAX >> depth) as u32,
                tail==(u32::MAX >> next) as u32, flag==(1u32 << bit) as u32 {}
    }
    assert(mask==(tail | flag) as u32 && (tail & flag) as u32==0u32);
    assert(flag as int==tail as int+1);
    assert(mask as u64==tail as u64+flag as u64
        && (query & tail) as u32<=tail) by(bit_vector)
        requires mask==(tail | flag) as u32,(tail & flag) as u32==0u32 {}
    assert(trie_route(query,depth) == ((((query >> bit) as u32) & 1u32)==1u32));
    assert(((((query >> bit) as u32) & 1u32)==1u32) == ((query & flag) as u32!=0u32)
        && ((query & flag) as u32==0u32 || (query & flag) as u32==flag))
        by(bit_vector) requires bit<32, flag==(1u32 << bit) as u32 {}
    assert((query & mask) as u32 as u64 ==
        (query & tail) as u32 as u64 + (query & flag) as u32 as u64)
        by(bit_vector) requires mask==(tail | flag) as u32,(tail & flag) as u32==0u32 {}
}

proof fn dense_traversal_lookup<T>(
    root:Link<T>,prefix:u32,depth:u32,n:int,query:u32,
)
    requires depth<=32,trie_wf(root,depth),canonical_prefix(prefix,depth),
        has_prefix(prefix,query,depth),0<=n<=dense_span(depth),
        dense_domain(root,prefix,depth,n),
    ensures dense_values(root,depth).len()==n,
        trie_read(root,query,depth) ==
            if dense_index(query,depth)<n {
                Some(dense_values(root,depth)[dense_index(query,depth)])
            } else { None },
    decreases 32int-depth as int,
{
    reveal_with_fuel(trie_wf,2);
    reveal_with_fuel(trie_read,2);
    reveal_with_fuel(dense_values,2);
    let mask=remaining_mask(depth);
    assert((prefix & mask) as u32==0u32);
    assert((prefix & !mask) as u32==prefix)
        by(bit_vector) requires (prefix & mask) as u32==0u32 {}
    assert(has_prefix(prefix,prefix,depth));
    assert(dense_index(prefix,depth)==0);
    match root {
        None => {
            assert(trie_read(root,prefix,depth).is_none());
            assert(n==0);
        },
        Some(node) => match *node {
            Node::Leaf(value) => {
                assert(depth==32);
                assert(remaining_mask(depth)==0u32);
                assert(dense_span(depth)==1);
                assert(trie_read(root,prefix,depth).is_some());
                assert(n==1);
                assert((query & 0u32) as u32==0u32) by(bit_vector);
                assert(dense_index(query,depth)==0);
            },
            Node::Branch(a,b) => {
                assert(depth<32);
                let next=(depth as int+1) as u32;
                let right=(prefix | (1u32 << ((31-depth) as u32))) as u32;
                let half=dense_span(next);
                dense_bit_index(query,depth);
                sparse_child_partition(prefix,query,depth);
                let left_n=if n<half { n } else { half };
                let right_n=n-left_n;
                assert(0<=left_n<=half && 0<=right_n<=half);
                assert forall |k:u32| has_prefix(prefix,k,next) implies
                    #[trigger] trie_read(a,k,next).is_some() == (dense_index(k,next)<left_n) by {
                    sparse_child_partition(prefix,k,depth);
                    dense_bit_index(k,depth);
                    assert(has_prefix(prefix,k,depth) && !trie_route(k,depth));
                    assert(trie_read(root,k,depth)==trie_read(a,k,next));
                    assert(trie_read(root,k,depth).is_some()==(dense_index(k,depth)<n));
                }
                assert forall |k:u32| has_prefix(right,k,next) implies
                    #[trigger] trie_read(b,k,next).is_some() == (dense_index(k,next)<right_n) by {
                    sparse_child_partition(prefix,k,depth);
                    dense_bit_index(k,depth);
                    assert(has_prefix(prefix,k,depth) && trie_route(k,depth));
                    assert(trie_read(root,k,depth)==trie_read(b,k,next));
                    assert(trie_read(root,k,depth).is_some()==(dense_index(k,depth)<n));
                }
                let tail=remaining_mask(next);
                assert((prefix & tail) as u32==0u32);
                assert((right & tail) as u32==0u32);
                assert((prefix & !tail) as u32==prefix && (right & !tail) as u32==right)
                    by(bit_vector) requires (prefix & tail) as u32==0u32,
                        (right & tail) as u32==0u32 {}
                assert(has_prefix(prefix,prefix,next));
                assert(has_prefix(right,right,next));
                dense_traversal_lookup(a,prefix,next,left_n,prefix);
                dense_traversal_lookup(b,right,next,right_n,right);
                assert(dense_values(a,next).len()==left_n);
                assert(dense_values(b,next).len()==right_n);
                assert(dense_values(root,depth)==dense_values(a,next)+dense_values(b,next));
                if trie_route(query,depth) {
                    assert(has_prefix(right,query,next));
                    dense_traversal_lookup(b,right,next,right_n,query);
                    if dense_index(query,depth)<n {
                        assert(left_n==half);
                        assert(dense_index(query,depth)==left_n+dense_index(query,next));
                        assert(dense_values(root,depth)[dense_index(query,depth)]==
                            dense_values(b,next)[dense_index(query,next)]);
                    }
                } else {
                    assert(has_prefix(prefix,query,next));
                    dense_traversal_lookup(a,prefix,next,left_n,query);
                    if dense_index(query,depth)<n {
                        assert(dense_index(query,depth)<left_n);
                        assert(dense_values(root,depth)[dense_index(query,depth)]==
                            dense_values(a,next)[dense_index(query,next)]);
                    }
                }
            },
        },
    }
}

"""


def verify_materialization(args, out, manifest, save):
    source = (ROOT / STORE).read_text()
    for token in ("trie_materialize_dense(&self.registers.root, self.register_len)",
                  "trie_materialize_sparse(&self.heap.root)",
                  "trie_materialize_dense(&self.output.root, self.output_len)"):
        if source.count(token) != 1:
            raise ValueError(f"materialization caller drift: {token}")
    start = source.index("type Link<T> =")
    end = source.index("#[derive(Clone)]\nstruct Trie", start)
    declaration = source[start:end]
    # Reuse actual well-formedness spec without unrelated suffix proof.
    wf_start = TRIE_SPECS.index("spec fn trie_wf<")
    wf_end = TRIE_SPECS.index("spec fn trie_read<", wf_start)
    wf = TRIE_SPECS[wf_start:wf_end]
    route = TRIE_SPECS[:TRIE_SPECS.index("spec fn trie_same_suffix(")]
    read = TRIE_SPECS[wf_end:TRIE_SPECS.index("spec fn borrowed_payload<")]

    sig, body = split_function(source, "right_prefix")
    sig = sig.replace(" -> u32", " -> (out: u32)")
    right = emit(sig, body, """    requires bit < 32,
    ensures out == ((key | (1u32 << bit)) as u32),""")
    sig, body = split_function(source, "trie_append_dense")
    body = replace_once(body, "                out.push(copied);", """
                proof {
                    assert(vstd::pervasive::cloned(*value,copied));
                    assert(copied == *value);
                }
                out.push(copied);""")
    # Keep a checked sequence associativity witness around the actual recursion.
    body = replace_once(body, "                trie_append_dense(left, depth + 1, out);\n                trie_append_dense(right, depth + 1, out);", """
                let ghost initial = out@;
                trie_append_dense(left, depth + 1, out);
                trie_append_dense(right, depth + 1, out);
                proof {
                    let a = dense_values(*left,((depth as int + 1) as u32));
                    let b = dense_values(*right,((depth as int + 1) as u32));
                    assert((initial + a) + b =~= initial + (a + b));
                }""")
    dense = emit(sig, body, """
    requires depth <= 32, trie_wf(*root,depth), obeys_clone_eq::<T>(),
    ensures final(out)@ == old(out)@ + dense_values(*root,depth),
    decreases 32int - depth as int,
""")
    sig, body = split_function(source, "trie_insert_sparse")
    body = replace_once(body, "                out.insert(prefix, copied);", """
                proof {
                    assert(vstd::pervasive::cloned(*value,copied));
                    assert(copied == *value);
                }
                out.insert(prefix, copied);""")
    sparse = emit(sig, body, """
    requires depth <= 32, trie_wf(*root,depth), obeys_clone_eq::<T>(),
        obeys_cmp::<u32>(), obeys_cmp_concrete_eq::<u32>(),
        borrowed_key_ordering_matches::<u32,u32>(), btree_map_inv(old(out)),
    ensures btree_map_inv(final(out)),
        final(out)@ == sparse_overlay(*root,prefix,depth,old(out)@),
    decreases 32int - depth as int,
""")

    sig,body=split_function(source,"trie_materialize_dense")
    sig=sig.replace(" -> Vec<T>"," -> (out: Vec<T>)")
    sig=replace_once(sig,"length: u32)","length: u32, Ghost(entry): Ghost<Seq<T>>)")
    body=replace_once(body,"    trie_append_dense(root, 0, &mut out);","""
    proof {
        assert((u32::MAX >> 0u32) as u32==u32::MAX
            && (0u32 & u32::MAX) as u32==0u32
            && (0u32 & !u32::MAX) as u32==0u32) by(bit_vector);
        assert(remaining_mask(0)==u32::MAX);
        assert forall |q:u32| has_prefix(0,q,0) implies
            #[trigger] trie_read(*root,q,0).is_some()==(dense_index(q,0)<entry.len()) by {
            assert((q & u32::MAX) as u32==q) by(bit_vector);
            assert(trie_read(*root,q,0)==dense_at(entry,q));
        }
        assert(dense_domain(*root,0,0,entry.len() as int));
        assert(canonical_prefix(0,0));
        assert(has_prefix(0,0,0));
        dense_traversal_lookup(*root,0,0,entry.len() as int,0);
        assert forall |i:int| 0<=i<entry.len() implies #[trigger] dense_values(*root,0)[i]==entry[i] by {
            let q=i as u32;
            assert(q as int==i);
            assert((q & !u32::MAX) as u32==0u32 && (q & u32::MAX) as u32==q) by(bit_vector);
            assert(has_prefix(0,q,0));
            dense_traversal_lookup(*root,0,0,entry.len() as int,q);
            assert(trie_read(*root,q,0)==dense_at(entry,q));
        }
        assert(dense_values(*root,0) =~= entry);
    }
    trie_append_dense(root, 0, &mut out);""")
    dense_materialize=emit(sig,body,"""
    requires trie_sequence_view(*root,entry), length as int==entry.len(), obeys_clone_eq::<T>(),
    ensures out@==entry,
""")
    sig,body=split_function(source,"trie_materialize_sparse")
    sig=sig.replace(" -> BTreeMap<u32, T>"," -> (out: BTreeMap<u32, T>)")
    body=replace_once(body,"    trie_insert_sparse(root, 0, 0, &mut out);","""
    proof {
        let view=sparse_overlay(*root,0,0,Map::empty());
        let target=trie_root_map(*root);
        assert forall |q:u32| #[trigger] view.dom().contains(q)==target.dom().contains(q) by {
            sparse_root_abstraction(*root,q);
            trie_root_map_lookup(*root,q);
        }
        assert forall |q:u32| #[trigger] view.dom().contains(q) implies view[q]==target[q] by {
            sparse_root_abstraction(*root,q);
            trie_root_map_lookup(*root,q);
        }
        assert(view =~= target);
    }
    trie_insert_sparse(root, 0, 0, &mut out);""")
    sparse_materialize=emit(sig,body,"""
    requires trie_wf(*root,0), obeys_clone_eq::<T>(),
        obeys_cmp::<u32>(), obeys_cmp_concrete_eq::<u32>(),
        borrowed_key_ordering_matches::<u32,u32>(),
    ensures btree_map_inv(&out), out@==trie_root_map(*root),
""")
    generated = ("""use std::sync::Arc;
use std::collections::BTreeMap;
use vstd::prelude::*;
use vstd::laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq};
use vstd::pervasive::obeys_clone_eq;
use vstd::std_specs::btree::{btree_map_inv, borrowed_key_ordering_matches};
verus! {
broadcast use vstd::std_specs::btree::group_btree_axioms;
""" + declaration + route + wf + read + ROOT_VIEWS + MATERIALIZATION_SPECS + SPARSE_REFINEMENT
                 + right + dense + sparse + dense_materialize + sparse_materialize + "\n}\n")
    qualify(args, out, manifest, save, "trie-materialization", generated,
            ["trie_append_dense", "trie_insert_sparse", "trie_materialize_dense", "trie_materialize_sparse"], 33,
            {"trie_append_dense": ("trie_append_dense(right, depth + 1, out);", "let _ = right;"),
             "trie_insert_sparse": ("out.insert(prefix, copied);", "let _ = copied;"),
             "trie_materialize_dense": ("trie_append_dense(root, 0, &mut out);", "let _ = root;"),
             "trie_materialize_sparse": ("trie_insert_sparse(root, 0, 0, &mut out);", "let _ = root;")})
