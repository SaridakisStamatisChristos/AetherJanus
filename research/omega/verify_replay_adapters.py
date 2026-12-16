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
    found = list(re.finditer(rf"(?m)^fn {name}(?:<[^>\n]+>)?\(", source))
    if len(found) != 1:
        raise ValueError(f"source inventory drift: {name}")
    start = found[0].start()
    open_at = source.index(" {\n", start)
    end = source.index("\n}", open_at)
    signature = source[start:open_at]
    body = source[open_at + 3:end]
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
    body = replace_once(body, "        index += 1;\n    }\n    let mut index = 0;", """
        proof {
            let extended = reads@.take(index as int + 1);
            assert(extended.drop_last() =~= reads@.take(index as int));
            assert(extended.last() == reads@[index as int]);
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
    body = replace_once(body, "        writes.insert(*key, value.clone());\n        index += 1;\n    }", """
        writes.insert(*key, value.clone());
        proof {
            let extended = changes@.take(index as int + 1);
            assert(extended.drop_last() =~= changes@.take(index as int));
            assert(extended.last() == changes@[index as int]);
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
            ["replay_record_effects"], 3,
            {"replay_record_effects": ("writes.insert(*key, value.clone());", "let _ = value;")})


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
        (trie_route(a,depth) == trie_route(b,depth) && trie_same_suffix(a,b,depth+1)),
{
    if depth == 31 {
        assert((((a << depth) as u32) == ((b << depth) as u32)) ==
            ((((a >> ((31u32-depth) as u32)) as u32) & 1u32) ==
             (((b >> ((31u32-depth) as u32)) as u32) & 1u32)))
            by(bit_vector) requires depth == 31 {}
    } else {
        assert((((a << depth) as u32) == ((b << depth) as u32)) ==
            (((((a >> ((31u32-depth) as u32)) as u32) & 1u32) ==
              (((b >> ((31u32-depth) as u32)) as u32) & 1u32)) &&
             (((a << ((depth+1u32) as u32)) as u32) ==
              ((b << ((depth+1u32) as u32)) as u32))))
            by(bit_vector) requires depth < 31 {}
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
                    && trie_wf(a,depth+1) && trie_wf(b,depth+1),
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
                trie_read(if trie_route(key,depth) { b } else { a },key,depth+1),
            _ => None,
        },
    }
}

spec fn borrowed_payload<T>(value: Option<&T>) -> Option<T> {
    match value { Some(v) => Some(*v), None => None }
}
"""


def verify_trie(args, out, manifest, save):
    source = (ROOT / STORE).read_text()
    for token in ("trie_lookup(&self.root, key, 0).cloned()",
                  "trie_change(&self.root, key, value, 0)"):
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
    body = replace_once(body, "    let right = branch_right(key, 31 - depth);", """
    proof {
        assert(trie_wf(*a,depth+1));
        assert(trie_wf(*b,depth+1));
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
        assert(trie_wf(result.0,depth));
        assert forall |query: u32| #[trigger] trie_read(result.0,query,depth) ==
            (if trie_same_suffix(key,query,depth) { value } else { trie_read(*root,query,depth) }) by {
            trie_suffix_split(key,query,depth);
            assert(trie_read(result.0,query,depth) ==
                trie_read(if trie_route(query,depth) { new_right } else { new_left },query,depth+1));
            assert(trie_read(*root,query,depth) ==
                trie_read(if trie_route(query,depth) { *b } else { *a },query,depth+1));
            if trie_route(query,depth) {
                if right {
                    assert(trie_read(new_right,query,depth+1) ==
                        if trie_same_suffix(key,query,depth+1) { value } else { trie_read(*b,query,depth+1) });
                } else { assert(new_right == *b); }
            } else {
                if !right {
                    assert(trie_read(new_left,query,depth+1) ==
                        if trie_same_suffix(key,query,depth+1) { value } else { trie_read(*a,query,depth+1) });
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
    generated = ("use std::sync::Arc;\nuse vstd::prelude::*;\nverus! {\n"
                 + declaration + TRIE_SPECS + branch + lookup + clone_link + change + "\n}\n")
    qualify(args, out, manifest, save, "trie-structural", generated,
            ["trie_lookup", "trie_clone_link", "trie_change"], 7,
            {"trie_lookup": ("trie_lookup(left, key, depth + 1)", "trie_lookup(right, key, depth + 1)"),
             "trie_clone_link": ("Some(Arc::clone(node))", "None"),
             "trie_change": ("if !right {", "if right {")})
