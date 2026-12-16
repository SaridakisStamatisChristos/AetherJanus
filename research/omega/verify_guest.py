#!/usr/bin/env python3
"""Composed deductive proof of actual scalar, metadata and guest-operation bodies.

The exact-number payload types are universally quantified in the extracted
Value/Instr declarations; their implementations are not modeled or assumed.
No executable function body is substituted. Only contracts and checked proof
hints are added. All earlier production obligations and mutations are retained.
"""
import argparse
import json
from pathlib import Path
import re

import verify_production as arithmetic
import verify_metadata as metadata

ROOT = arithmetic.ROOT
IR = "crates/janus-ir/src/lib.rs"
REF = "crates/janus-ref/src/lib.rs"
SCRIPT = "research/omega/verify_guest.py"

NAMES = ["decode_binary", "decode_unary", "bit_bool", "bit_i64", "bit_u64",
         "compare_order", "compare_bool", "compare_i64", "compare_u64",
         "shift_i64", "shift_u64", "neg_i64", "binary_value", "unary_value",
         "effect"]

# Independent specification of instruction identity and register order.
BINARY = {
    "Add": "Arithmetic(Arithmetic::Add)", "Sub": "Arithmetic(Arithmetic::Sub)",
    "Mul": "Arithmetic(Arithmetic::Mul)", "Div": "Arithmetic(Arithmetic::Div)",
    "Rem": "Arithmetic(Arithmetic::Rem)", "And": "Bit(Bit::And)",
    "Or": "Bit(Bit::Or)", "Xor": "Bit(Bit::Xor)",
    "Shl": "Shift(true)", "Shr": "Shift(false)",
    "Eq": "Compare(Compare::Eq)", "Ne": "Compare(Compare::Ne)",
    "Lt": "Compare(Compare::Lt)", "Le": "Compare(Compare::Le)",
    "Gt": "Compare(Compare::Gt)", "Ge": "Compare(Compare::Ge)",
}
ALL_INSTR = ["Nop", "Const", "Mov", "Add", "Sub", "Mul", "Div", "Rem",
             "Neg", "And", "Or", "Xor", "Not", "Shl", "Shr",
             "Eq", "Ne", "Lt", "Le", "Gt", "Ge", "Select",
             "Load", "Store", "Read", "Emit", "Jmp", "Br", "Assert", "Halt"]
ENUMS = """#[derive(Clone, Copy)]
pub(crate) enum Bit {
    And,
    Or,
    Xor,
}

#[derive(Clone, Copy)]
pub(crate) enum Compare {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Copy)]
pub(crate) enum BinaryOp {
    Arithmetic(Arithmetic),
    Bit(Bit),
    Shift(bool),
    Compare(Compare),
}

#[derive(Clone, Copy)]
pub(crate) enum UnaryOp {
    Neg,
    Not,
}"""


def declaration(source, name):
    matches = list(re.finditer(rf"pub enum {name} \{{\n(.*?)\n\}}", source, re.S))
    if len(matches) != 1:
        raise ValueError(f"unexpected production {name} declaration")
    return matches[0].group(0)


def types(ir):
    value = declaration(ir, "Value")
    # Only serde field attributes are stripped. Every variant is checked.
    value = re.sub(r"(?m)^    #\[serde\(with = \"(?:signed|unsigned)\"\)\]\n", "", value)
    expected = """pub enum Value {
    Bool(bool),
    I64(i64),
    U64(u64),
    Bigint(exact::Int),
    Rational(exact::Rational),
}"""
    if value != expected:
        raise ValueError("Value declaration drift")
    value = value.replace("enum Value {", "enum Value<I, R> {")
    value = value.replace("Bigint(exact::Int)", "Bigint(I)").replace("Rational(exact::Rational)", "Rational(R)")
    instr = declaration(ir, "Instr")
    names = re.findall(r"(?m)^    (\w+) \{", instr)
    if names != ALL_INSTR or instr.count("value: Value,") != 1 or "#" in instr:
        raise ValueError("Instr declaration drift")
    # All instruction fields except Const payload are unchanged.
    instr = instr.replace("enum Instr {", "enum Instr<V> {").replace("value: Value,", "value: V,")
    return value + "\n\n" + instr


def decode_spec():
    # Build specifications over full real variant inventory. Operand positions
    # are explicit and distinguish shift count from the left-hand register.
    arms = []
    for name in ALL_INSTR:
        if name not in BINARY:
            continue
        if name in ("Shl", "Shr"):
            arms.append(f"        Instr::{name} {{ dst, value, count }} => Ok((BinaryOp::{BINARY[name]}, *dst, *value, *count)),")
        else:
            arms.append(f"        Instr::{name} {{ dst, lhs, rhs }} => Ok((BinaryOp::{BINARY[name]}, *dst, *lhs, *rhs)),")
    return """spec fn spec_decode_binary<V>(i: &Instr<V>) -> Result<(BinaryOp, u32, u32, u32), Error> {
    match i {
""" + "\n".join(arms) + """
        _ => Err(Error::Invariant),
    }
}

spec fn spec_decode_unary<V>(i: &Instr<V>) -> Result<(UnaryOp, u32, u32), Error> {
    match i {
        Instr::Neg { dst, src } => Ok((UnaryOp::Neg, *dst, *src)),
        Instr::Not { dst, src } => Ok((UnaryOp::Not, *dst, *src)),
        _ => Err(Error::Invariant),
    }
}
"""


def specs():
    out = [decode_spec()]
    out.append("""spec fn spec_compare_order(op: Compare, less: bool, equal: bool) -> bool {
    match op {
        Compare::Eq => equal,
        Compare::Ne => !equal,
        Compare::Lt => less,
        Compare::Le => less || equal,
        Compare::Gt => !less && !equal,
        Compare::Ge => !less,
    }
}""")
    for ty in ("bool", "i64", "u64"):
        if ty == "bool":
            bit = ("a && b", "a || b", "a != b")
            cmp = ("a == b", "a != b", "!a && b", "!a || b", "a && !b", "a || !b")
        else:
            bit = tuple(f"(a {sym} b) as {ty}" for sym in ("&", "|", "^"))
            cmp = tuple(f"a {sym} b" for sym in ("==", "!=", "<", "<=", ">", ">="))
        out.append(f"""spec fn spec_bit_{ty}(op: Bit, a: {ty}, b: {ty}) -> {ty} {{
    match op {{
""" + "\n".join(f"        Bit::{op} => {expr}," for op, expr in zip(("And", "Or", "Xor"), bit)) + "\n    }\n}")
        out.append(f"""spec fn spec_compare_{ty}(op: Compare, a: {ty}, b: {ty}) -> bool {{
    match op {{
""" + "\n".join(f"        Compare::{op} => {expr}," for op, expr in zip(("Eq", "Ne", "Lt", "Le", "Gt", "Ge"), cmp)) + "\n    }\n}")
    for ty in ("i64", "u64"):
        out.append(f"""spec fn spec_shift_{ty}(left: bool, a: {ty}, n: u64) -> Result<{ty}, Fault> {{
    if n >= 64 {{ Err(Fault::InvalidShift) }}
    else if left {{ Ok((a << n) as {ty}) }}
    else {{ Ok((a >> n) as {ty}) }}
}}""")
    out.append("""spec fn spec_neg_i64(a: i64) -> Result<i64, Fault> {
    if a == i64::MIN { Err(Fault::Overflow) }
    else { Ok((-(a as int)) as i64) }
}

spec fn spec_fixed_fault(e: ArithmeticFault) -> Fault {
    match e {
        ArithmeticFault::DivideByZero => Fault::DivideByZero,
        ArithmeticFault::Overflow => Fault::Overflow,
    }
}""")
    # Typed scalar semantics compose the independently checked arithmetic
    # contracts, bit-vector operators, and comparison/shift specifications.
    out.append("""spec fn spec_binary_value<I, R>(op: BinaryOp, a: &Value<I, R>, b: &Value<I, R>) -> Option<Result<Value<I, R>, Fault>> {
    match op {
        BinaryOp::Arithmetic(op) => match (a, b) {
            (Value::I64(a), Value::I64(b)) => Some(match spec_arithmetic_i64(op, *a, *b) {
                Ok(v) => Ok(Value::I64(v)),
                Err(f) => Err(spec_fixed_fault(f)),
            }),
            (Value::U64(a), Value::U64(b)) => Some(match spec_arithmetic_u64(op, *a, *b) {
                Ok(v) => Ok(Value::U64(v)),
                Err(f) => Err(spec_fixed_fault(f)),
            }),
            _ => None,
        },
        BinaryOp::Bit(op) => match (a, b) {
            (Value::Bool(a), Value::Bool(b)) => Some(Ok(Value::Bool(spec_bit_bool(op, *a, *b)))),
            (Value::I64(a), Value::I64(b)) => Some(Ok(Value::I64(spec_bit_i64(op, *a, *b)))),
            (Value::U64(a), Value::U64(b)) => Some(Ok(Value::U64(spec_bit_u64(op, *a, *b)))),
            _ => None,
        },
        BinaryOp::Compare(op) => match (a, b) {
            (Value::Bool(a), Value::Bool(b)) => Some(Ok(Value::Bool(spec_compare_bool(op, *a, *b)))),
            (Value::I64(a), Value::I64(b)) => Some(Ok(Value::Bool(spec_compare_i64(op, *a, *b)))),
            (Value::U64(a), Value::U64(b)) => Some(Ok(Value::Bool(spec_compare_u64(op, *a, *b)))),
            _ => None,
        },
        BinaryOp::Shift(left) => match b {
            Value::U64(n) => if *n >= 64 { Some(Err(Fault::InvalidShift)) }
                else { match a {
                    Value::I64(a) => Some(match spec_shift_i64(left, *a, *n) {
                        Ok(v) => Ok(Value::I64(v)), Err(f) => Err(f),
                    }),
                    Value::U64(a) => Some(match spec_shift_u64(left, *a, *n) {
                        Ok(v) => Ok(Value::U64(v)), Err(f) => Err(f),
                    }),
                    _ => None,
                } },
            _ => None,
        },
    }
}

spec fn spec_unary_value<I, R>(op: UnaryOp, a: &Value<I, R>) -> Option<Result<Value<I, R>, Fault>> {
    match (op, a) {
        (UnaryOp::Neg, Value::I64(a)) => Some(match spec_neg_i64(*a) {
            Ok(v) => Ok(Value::I64(v)), Err(f) => Err(f),
        }),
        (UnaryOp::Not, Value::Bool(a)) => Some(Ok(Value::Bool(!*a))),
        (UnaryOp::Not, Value::I64(a)) => Some(Ok(Value::I64((!*a) as i64))),
        (UnaryOp::Not, Value::U64(a)) => Some(Ok(Value::U64((!*a) as u64))),
        _ => None,
    }
}

spec fn spec_effect<T>(dst: u32, result: Result<T, Fault>) -> (Option<(u32, T)>, Status) {
    match result {
        Ok(v) => (Some((dst, v)), Status::Running),
        Err(f) => (None, Status::Fault(f)),
    }
}""")
    return "\n\n".join(out)


CONTRACTS = {
    "decode_binary": "spec_decode_binary(i)", "decode_unary": "spec_decode_unary(i)",
    "compare_order": "spec_compare_order(op, less, equal)",
    "neg_i64": "spec_neg_i64(a)", "binary_value": "spec_binary_value(op, a, b)",
    "unary_value": "spec_unary_value(op, a)", "effect": "spec_effect(dst, result)",
}
for ty in ("bool", "i64", "u64"):
    CONTRACTS[f"bit_{ty}"] = f"spec_bit_{ty}(op, a, b)"
    CONTRACTS[f"compare_{ty}"] = f"spec_compare_{ty}(op, a, b)"
for ty in ("i64", "u64"):
    CONTRACTS[f"shift_{ty}"] = f"spec_shift_{ty}(left, a, n)"


def extract_guest(source, crate):
    imports = ("use crate::fixed_width::{arithmetic_i64, arithmetic_u64, Arithmetic};\n"
               "use crate::metadata::fixed_fault;\n"
               + ("use crate::{Error, Fault, Status};\nuse janus_ir::{Instr, Value};\n\n"
                  if crate == "janus-ref" else
                  "use janus_ir::{Instr, Value};\nuse janus_ref::{Error, Fault, Status};\n\n"))
    prefix = imports + ENUMS + "\n\n"
    if not source.startswith(prefix):
        raise ValueError("guest operation imports/enums drift")
    rest = source[len(prefix):].strip()
    pattern = r"pub\(crate\) fn (\w+)(<T>)?\((.*?)\) -> (.*?) \{\n(.*?)\n\}"
    matches = list(re.finditer(pattern, rest, re.S))
    if [m.group(1) for m in matches] != NAMES:
        raise ValueError("unexpected guest operation inventory")
    if rest != "\n\n".join(m.group(0) for m in matches):
        raise ValueError("unexpected content outside guest function bodies")
    out = [ENUMS, specs()]
    for m in matches:
        name, generic, args, result, body = m.groups()
        if re.search(r"\b(assume|admit|axiom|external_body|trusted|unsafe|proof|spec)\b|#|!\s*\(", body):
            raise ValueError(f"unsupported proof or conditional source in {name}")
        # Payload-parametric type translation; no body changes.
        generic = generic or ""
        if name in ("decode_binary", "decode_unary"):
            if args != "i: &Instr":
                raise ValueError("instruction signature drift")
            generic, args = "<V>", "i: &Instr<V>"
        elif name in ("binary_value", "unary_value"):
            if args.count("&Value") != (2 if name == "binary_value" else 1):
                raise ValueError("value signature drift")
            generic = "<I, R>"
            args = args.replace("&Value", "&Value<I, R>")
            if result != "Option<Result<Value, Fault>>":
                raise ValueError("value result signature drift")
            result = "Option<Result<Value<I, R>, Fault>>"
        hints = ""
        if name == "shift_i64" and crate == "janus-vm":
            # Checked bit-vector identity: changing signedness at fixed
            # width preserves the left-shift bit pattern. No Rust rewrite.
            hints = """    proof {
        if n < 64 {
            assert((((a as u64) << n) as i64) == ((a << n) as i64)) by(bit_vector)
                requires n < 64 { }
        }
    }
"""
        out.append(f"pub(crate) fn {name}{generic}({args}) -> (out: {result})\n"
                   f"    ensures out == {CONTRACTS[name]},\n"
                   "{\n" + hints + body + "\n}")
    return "\n\n".join(out)


def body_only(s, name, transform):
    found = list(re.finditer(rf"(?m)^pub\(crate\) fn {name}(?:<[^>]+>)?\(", s))
    if len(found) != 1:
        raise ValueError(f"mutation function drift {name}")
    start = found[0].start()
    end = s.index("\n}", start) + 2
    body_start = s.index("\n{\n", start, end) + 3
    body = s[body_start:end]
    changed = transform(body)
    if changed == body:
        raise ValueError(f"mutation unchanged: {name}")
    return s[:body_start] + changed + s[end:]


def guest_mutation(s, name):
    def mutate(body):
        if name == "decode_binary":
            old, new = "BinaryOp::Arithmetic(Arithmetic::Add), *dst, *lhs, *rhs", "BinaryOp::Arithmetic(Arithmetic::Sub), *dst, *lhs, *rhs"
        elif name == "decode_unary":
            old, new = "(UnaryOp::Neg, *dst, *src)", "(UnaryOp::Not, *dst, *src)"
        elif name.startswith("bit_"):
            return "    a\n}"
        elif name.startswith("compare_"):
            return "    false\n}"
        elif name.startswith("shift_"):
            # Preserve the checked ghost identity and mutate the executable
            # right-shift return, so verifier proof count cannot drift.
            old, new = "Ok(a >> n)", "Ok(a)"
        elif name == "neg_i64":
            return "    Ok(a)\n}"
        elif name == "binary_value":
            old, new = "Ok(v) => Ok(Value::I64(v))", "Ok(v) => Ok(Value::I64(0))"
        elif name == "unary_value":
            old, new = "Some(Ok(Value::Bool(!*a)))", "Some(Ok(Value::Bool(*a)))"
        elif name == "effect":
            old, new = "(Some((dst, value)), Status::Running)", "(None, Status::Running)"
        else:
            raise ValueError(name)
        if old not in body:
            raise ValueError(f"mutation site drift {name}")
        return body.replace(old, new, 1)
    return body_only(s, name, mutate)


def strip_wrapper(s):
    if s.count("verus! {\n") != 1 or not s.endswith("}\n"):
        raise ValueError("unexpected proof wrapper")
    return s.split("verus! {\n", 1)[1][:-2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verus", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    paths = [IR, REF, SCRIPT, arithmetic.SCRIPT, metadata.SCRIPT, arithmetic.PIN]
    for crate in arithmetic.ENGINES.values():
        paths.extend(f"crates/{crate}/src/{n}.rs" for n in ("lib", "fixed_width", "metadata", "guest_ops"))
    paths = sorted(set(paths))
    for p in paths:
        if (ROOT / p).read_bytes() != arithmetic.git("show", "HEAD:" + p):
            raise ValueError(f"uncommitted source drift: {p}")
    ref = (ROOT / REF).read_text()
    decls = "\n\n".join(metadata.enum_decl(ref, n) for n in ("Fault", "Status", "Error"))
    projected = types((ROOT / IR).read_text())
    manifest = {"source_commit": arithmetic.git("rev-parse", "HEAD").decode().strip(),
                "files": {p: arithmetic.digest((ROOT / p).read_bytes()) for p in paths},
                "scope": "scalar arithmetic + metadata + instruction/typed-value/effect calculation; actual storage and ordered event application remain open",
                "datatype_projection": "full actual Instr<V> and Value<I,R>, universally quantified opaque payloads; executable bodies unchanged",
                "engines": {}}
    def save():
        (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    save()
    for engine, crate in arithmetic.ENGINES.items():
        path = ROOT / f"crates/{crate}/src"
        lib = (path / "lib.rs").read_text()
        guest = (path / "guest_ops.rs").read_text()
        if "mod guest_ops;" not in lib or "mod fixed_width;" not in lib or "mod metadata;" not in lib:
            raise ValueError("production module linkage missing")
        for name in ("decode_binary", "decode_unary", "binary_value", "unary_value", "effect", "compare_order"):
            if f"guest_ops::{name}(" not in lib:
                raise ValueError(f"production caller missing {name}")
        for name in metadata.NAMES[crate]:
            token = "fixed_fault(" if name == "fixed_fault" else f"metadata::{name}("
            if token not in (guest if name == "fixed_fault" else lib):
                raise ValueError(f"metadata caller missing {name}")
        fixed = (path / "fixed_width.rs").read_text()
        old_arithmetic = strip_wrapper(arithmetic.extract(fixed, engine))
        old_metadata = strip_wrapper(metadata.extract((path / "metadata.rs").read_text(), crate, decls))
        generated = ("use vstd::prelude::*;\nuse vstd::arithmetic::div_mod::{rust_div, rust_rem};\n"
                     "use vstd::arithmetic::mul::*;\nverus! {\n"
                     + old_arithmetic + "\n" + old_metadata + "\n" + projected + "\n\n"
                     + extract_guest(guest, crate) + "\n}\n")
        # Verus's generated enum projection functions require public symbols.
        # This widens visibility in the verification translation only.
        generated = generated.replace("pub(crate) enum ", "pub enum ")
        target = out / f"{engine}_production.rs"
        target.write_text(generated)
        old_names = arithmetic.FUNCTIONS + arithmetic.DISPATCH
        meta_names = metadata.NAMES[crate]
        names = old_names + meta_names + NAMES
        # Seven derived Clone obligations; the optimized bit-vector
        # identity is an additional separately counted proof query.
        expected = len(names) + 7 + (1 if engine == "optimized" else 0)
        ev = {"generated_sha256": arithmetic.digest(target.read_bytes()), "functions": names,
              "positive": "NOT_RUN", "mutations": {}}
        manifest["engines"][engine] = ev
        save()
        code, log = arithmetic.verify(args.verus.resolve(), target, out / f"{engine}_positive.log")
        if code or not re.search(rf"verification results::\s*{expected} verified,\s*0 errors", log):
            ev["positive"] = "FAIL"
            save()
            raise SystemExit(f"{engine} composed proof failed or count drift (expected {expected})")
        ev["positive"] = "PASS"
        save()
        for name in names:
            if name in old_names:
                mutant = arithmetic.mutate(generated, name)
            elif name in meta_names:
                mutant = metadata.mutate(generated, name)
            else:
                mutant = guest_mutation(generated, name)
            m = out / f"{engine}_mutant_{name}.rs"
            m.write_text(mutant)
            code, log = arithmetic.verify(args.verus.resolve(), m, out / f"{engine}_mutant_{name}.log")
            passed = (code != 0 and "postcondition" in log.lower()
                      and re.search(rf"verification results::\s*{expected - 1} verified,\s*1 errors", log))
            ev["mutations"][name] = "REJECTED" if passed else "FAIL"
            save()
            if not passed:
                raise SystemExit(f"mutation not rejected at exactly one obligation: {engine}/{name}")
    total = sum(len(e["functions"]) for e in manifest["engines"].values())
    print(f"OMEGA composed: {total} production bodies verified, {total} semantic mutations rejected")


if __name__ == "__main__":
    main()
