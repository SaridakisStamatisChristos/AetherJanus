#!/usr/bin/env python3
"""Composed deductive proof of actual scalar, metadata and guest-operation bodies.

The exact-number payload types are universally quantified in the extracted
Value/Instr declarations; their implementations are not modeled or assumed.
No executable function body is substituted. Only contracts and checked proof
hints are added. All earlier production obligations and mutations are retained.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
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



STATE_NAMES = {
    "janus-ref": ["ordered_push", "select_operand", "checked_address", "assertion_status",
                  "apply_register_write", "apply_step_metadata", "consume_tape_cursor",
                  "read_control_bool", "execute_control", "scalar_copy", "scalar_plan", "execute_fixed"],
    "janus-vm": ["ordered_push", "select_operand", "checked_address", "assertion_status",
                 "record_tape_cursor", "replay_bounds", "replay_final_metadata",
                 "replay_payload_delta", "replay_heap_payload", "replay_external_read", "replay_record_cap"],
}
STATE_CONTRACTS = {
    "ordered_push": ("", "final(log)@ == old(log)@.push(entry),"),
    "select_operand": ("", "out == (if cond { yes } else { no }),"),
    "checked_address": ("", "out == (if index < capacity as u64 { Some(index as u32) } else { None }),"),
    "assertion_status": ("", "out == (if cond { Status::Running } else { Status::AssertFailed }),"),
    "apply_register_write": ("(reg as int) < old(registers)@.len(),",
        "final(registers)@ == old(registers)@.update(reg as int, value),\n"
        "        final(writes)@ == old(writes)@.push((Location::Register(reg), logged)),"),
    "apply_step_metadata": ("", """match result {
        Ok((p, s, f, t)) => out == Ok(()) && *final(pc) == p && *final(step) == s
            && *final(fuel) == f && *final(status) == t && *final(event_status) == t,
        Err(e) => out == Err(e) && *final(pc) == *old(pc) && *final(step) == *old(step)
            && *final(fuel) == *old(fuel) && *final(status) == *old(status)
            && *final(event_status) == *old(event_status),
    },"""),
    "consume_tape_cursor": ("*old(cursor) < u64::MAX,",
        "*final(cursor) == *old(cursor) + 1,\n"
        "        final(writes)@ == old(writes)@.push((Location::Cursor, Value::U64(*final(cursor)))),"),
    "record_tape_cursor": ("cursor < u64::MAX,",
        "final(writes)@ == old(writes)@.push((Location::Cursor, Value::U64((cursor + 1) as u64))),"),
    "read_control_bool": ("",
        "out == spec_control_bool(registers@, reg),\n"
        "        final(reads)@ == spec_control_log(old(reads)@, reg, out),"),
    "execute_control": ("",
        "out == spec_control(instr, registers@, old(reads)@, origin).0,\n"
        "        final(reads)@ == spec_control(instr, registers@, old(reads)@, origin).1,"),
    "replay_external_read": ("", "out == (!written && !recorded),"),
    "replay_record_cap": ("", "out == (cap > 0 && cap <= limit),"),
    "replay_bounds": ("", """out == (root.0 && root.1 == Status::Running
        && root.2 == segment.0 && segment.1 > 0 && segment.1 <= distance
        && segment.1 as int <= root.3 as int
        && root.4 as int + segment.2 as int <= output_limit as int),"""),
    "replay_final_metadata": ("", """out == (
        if length == 0 || fuel < length { Err(Error::Invariant) }
        else if step as int + length as int > u64::MAX as int { Err(Error::Limit) }
        else { Ok(((step as int + length as int) as u64, (fuel as int - length as int) as u64,
            if intrinsic == Status::Running && fuel == length { Status::FuelExhausted }
            else { intrinsic })) }),"""),
    "replay_payload_delta": ("", """out == (
        if previous > bytes || bytes as int - previous as int + replacement as int > usize::MAX as int {
            Err(Error::Invariant)
        } else { Ok((bytes as int - previous as int + replacement as int) as usize) }),"""),
    "replay_heap_payload": ("", "out == (if is_heap && is_default { 0 } else { bytes }),"),
    "scalar_copy": ("", "out == spec_scalar_copy(value),"),
    "scalar_plan": ("", "out == spec_scalar_plan(instr, source@),"),
    "execute_fixed": ("",
        "(out, final(target)@, final(reads)@, final(writes)@) == "
        "spec_execute_fixed(instr, source@, old(target)@, old(reads)@, old(writes)@),"),
}
STATE_MUTATIONS = {
    "ordered_push": ("log.push(entry);", "let _ = entry;"),
    "select_operand": ("        yes\n", "        no\n"),
    "checked_address": ("Some(index as u32)", "Some(0)"),
    "assertion_status": ("Status::AssertFailed", "Status::Running"),
    "apply_register_write": ("registers[reg as usize] = value;", "let _ = value;"),
    "apply_step_metadata": ("*fuel = f;", "*fuel = 0;"),
    "consume_tape_cursor": ("*cursor += 1;", "*cursor += 0;"),
    "record_tape_cursor": ("Value::U64(cursor + 1)", "Value::U64(cursor)"),
    "read_control_bool": ("Ok(c)", "Ok(!c)"),
    "execute_control": ("Instr::Jmp { target } => (*target, Status::Running),",
                        "Instr::Jmp { target } => (next, Status::Running),"),
    "replay_external_read": ("!written && !recorded", "!written || !recorded"),
    "replay_record_cap": ("cap != 0 && cap <= limit", "cap != 0 || cap <= limit"),
    "replay_bounds": ("length > distance", "length > usize::MAX"),
    "replay_final_metadata": ("fuel.checked_sub(length)", "fuel.checked_sub(0)"),
    "replay_payload_delta": ("remaining.checked_add(replacement)", "remaining.checked_add(0)"),
    "replay_heap_payload": ("if is_heap && is_default", "if is_heap || is_default"),
    "scalar_copy": ("Some(Value::Bool(*v))", "Some(Value::Bool(!*v))"),
    "scalar_plan": ("(dst, (lhs, a), Some((rhs, b)), result)", "(dst, (rhs, a), Some((lhs, b)), result)"),
    "execute_fixed": ("Ok(Some(status))", "Ok(Some(Status::Running))"),
}
STORE = "crates/janus-store/src/lib.rs"
STORE_CONTRACTS = {
    "branch_right": ("bit < 32,", "out == (((key >> bit) as u32 & 1u32) == 1u32),"),
    "right_prefix": ("bit < 32,", "out == ((key | (1u32 << bit)) as u32),"),
    "patch_payload": ("", """out == (
        if previous > bytes || bytes as int - previous as int + replacement as int > usize::MAX as int {
            None
        } else { Some((bytes as int - previous as int + replacement as int) as usize) }),"""),
    "patch_output_fits": ("", "out == (current as int + added as int <= limit as int),"),
}
STORE_MUTATIONS = {
    "branch_right": ("key & (1 << bit) != 0", "key & (1 << bit) == 0"),
    "right_prefix": ("key | (1 << bit)", "key & (1 << bit)"),
    "patch_payload": ("remaining.checked_add(replacement)", "remaining.checked_add(0)"),
    "patch_output_fits": ("total <= limit", "total < limit"),
}



CONTROL_SPECS = """
spec fn spec_control_bool<I, R>(registers: Seq<Value<I, R>>, reg: u32) -> Result<bool, Error> {
    if (reg as int) >= registers.len() {
        Err(Error::Invariant)
    } else {
        match registers[reg as int] {
            Value::Bool(c) => Ok(c),
            _ => Err(Error::Invariant),
        }
    }
}

spec fn spec_control_log<I, R>(reads: Seq<(Location, Value<I, R>)>, reg: u32,
    result: Result<bool, Error>) -> Seq<(Location, Value<I, R>)> {
    match result {
        Ok(c) => reads.push((Location::Register(reg), Value::Bool(c))),
        Err(_) => reads,
    }
}

spec fn spec_control_finish(pc: u32, proposed: u32, step: u64, fuel: u64,
    intrinsic: Status) -> Result<(u32, u64, u64, Status), Error> {
    if fuel == 0 { Err(Error::Invariant) }
    else if step == u64::MAX { Err(Error::Limit) }
    else { Ok((spec_pc(pc, proposed, intrinsic), (step as int + 1) as u64,
        (fuel as int - 1) as u64, spec_status(intrinsic, fuel))) }
}

spec fn spec_control<I, R>(instr: &Instr<Value<I, R>>, registers: Seq<Value<I, R>>,
    reads: Seq<(Location, Value<I, R>)>, origin: (u32, u64, u64))
    -> (Result<(u32, u64, u64, Status), Error>, Seq<(Location, Value<I, R>)>) {
    let (pc, step, fuel) = origin;
    let next = (pc as int + 1) as u32;
    if pc == u32::MAX {
        (Err(Error::Limit), reads)
    } else {
        match instr {
            Instr::Nop { .. } => (spec_control_finish(pc, next, step, fuel, Status::Running), reads),
            Instr::Jmp { target } => (spec_control_finish(pc, *target, step, fuel, Status::Running), reads),
            Instr::Halt { .. } => (spec_control_finish(pc, next, step, fuel, Status::Halted), reads),
            Instr::Br { cond, yes, no } => {
                match spec_control_bool(registers, *cond) {
                    Err(e) => (Err(e), reads),
                    Ok(c) => (spec_control_finish(pc, if c { *yes } else { *no }, step, fuel,
                        Status::Running), reads.push((Location::Register(*cond), Value::Bool(c)))),
                }
            },
            Instr::Assert { cond } => {
                match spec_control_bool(registers, *cond) {
                    Err(e) => (Err(e), reads),
                    Ok(c) => (spec_control_finish(pc, next, step, fuel,
                        if c { Status::Running } else { Status::AssertFailed }),
                        reads.push((Location::Register(*cond), Value::Bool(c)))),
                }
            },
            _ => (Err(Error::Invariant), reads),
        }
    }
}
"""



FIXED_ALIAS = "type FixedPlan<V> = (u32, (u32, V), Option<(u32, V)>, Result<V, Fault>);"
FIXED_SPECS = """
spec fn spec_scalar_copy<I, R>(value: &Value<I, R>) -> Option<Value<I, R>> {
    match value {
        Value::Bool(_) | Value::I64(_) | Value::U64(_) => Some(*value),
        _ => None,
    }
}

spec fn spec_scalar_plan<I, R>(instr: &Instr<Value<I, R>>, source: Seq<Value<I, R>>)
    -> Result<Option<FixedPlan<Value<I, R>>>, Error> {
    match spec_decode_binary(instr) {
        Ok((op, dst, lhs, rhs)) => {
            if (lhs as int) >= source.len() || (rhs as int) >= source.len() {
                Err(Error::Invariant)
            } else {
                match (spec_scalar_copy(&source[lhs as int]), spec_scalar_copy(&source[rhs as int])) {
                    (Some(a), Some(b)) => match spec_binary_value(op, &a, &b) {
                        Some(result) => Ok(Some((dst, (lhs, a), Some((rhs, b)), result))),
                        None => Ok(None),
                    },
                    _ => Ok(None),
                }
            }
        },
        Err(_) => match spec_decode_unary(instr) {
            Err(e) => Err(e),
            Ok((op, dst, src)) => {
                if (src as int) >= source.len() {
                    Err(Error::Invariant)
                } else {
                    match spec_scalar_copy(&source[src as int]) {
                        None => Ok(None),
                        Some(a) => match spec_unary_value(op, &a) {
                            None => Ok(None),
                            Some(result) => Ok(Some((dst, (src, a), None, result))),
                        },
                    }
                }
            },
        },
    }
}

spec fn spec_execute_fixed<I, R>(instr: &Instr<Value<I, R>>, source: Seq<Value<I, R>>,
    target: Seq<Value<I, R>>, reads: Seq<(Location, Value<I, R>)>,
    writes: Seq<(Location, Value<I, R>)>)
    -> (Result<Option<Status>, Error>, Seq<Value<I, R>>, Seq<(Location, Value<I, R>)>,
        Seq<(Location, Value<I, R>)>) {
    match spec_scalar_plan(instr, source) {
        Err(e) => (Err(e), target, reads, writes),
        Ok(None) => (Ok(None), target, reads, writes),
        Ok(Some((dst, first, second, result))) => {
            let first_log = reads.push((Location::Register(first.0), first.1));
            let full_log = match second {
                Some((r, v)) => first_log.push((Location::Register(r), v)),
                None => first_log,
            };
            match result {
                Err(f) => (Ok(Some(Status::Fault(f))), target, full_log, writes),
                Ok(v) => {
                    if (dst as int) >= target.len() {
                        (Err(Error::Invariant), target, reads, writes)
                    } else {
                        match spec_scalar_copy(&v) {
                            None => (Ok(None), target, reads, writes),
                            Some(logged) => (Ok(Some(Status::Running)), target.update(dst as int, v),
                                full_log, writes.push((Location::Register(dst), logged))),
                        }
                    }
                },
            }
        },
    }
}
"""

def fixed_specs(source):
    if source.count(FIXED_ALIAS) != 1:
        raise ValueError("fixed plan alias drift")
    return FIXED_ALIAS + "\n" + FIXED_SPECS




REPLAY_LEMMAS = """
spec fn replay_overlay<T>(entry: T, last_write: Option<T>) -> T {
    match last_write {
        Some(value) => value,
        None => entry,
    }
}

// Conditional local observation theorem: the map adapters must establish
// the last-write and first-read premises for each actual ordered read.
proof fn replay_observation_agreement<T>(
    source: T, alternate: T, last_write: Option<T>, recorded: Option<T>,
)
    requires last_write.is_some() || (recorded == Some(source) && recorded == Some(alternate)),
    ensures replay_overlay(source, last_write) == replay_overlay(alternate, last_write),
{
    match last_write {
        Some(_) => {},
        None => {
            assert(recorded == Some(source));
            assert(recorded == Some(alternate));
            assert(source == alternate);
        },
    }
}

// The newest write supersedes an earlier write, independent of entry value.
proof fn replay_overwrite_composition<T>(entry: T, previous: Option<T>, newest: T)
    ensures replay_overlay(replay_overlay(entry, previous), Some(newest))
        == replay_overlay(entry, Some(newest)),
{
    assert(replay_overlay(replay_overlay(entry, previous), Some(newest)) == newest);
    assert(replay_overlay(entry, Some(newest)) == newest);
}

"""

REPLAY_COMPOSITION = """
// Pointwise ordered-write semantics over an arbitrary location type.
// The map adapter must establish that its lookup is replay_last_write.
spec fn replay_last_write<K, V>(writes: Seq<(K, V)>, key: K) -> Option<V>
    decreases writes.len(),
{
    if writes.len() == 0 {
        None
    } else {
        let last = writes.last();
        if last.0 == key { Some(last.1) }
        else { replay_last_write(writes.drop_last(), key) }
    }
}

spec fn replay_sequential_cell<K, V>(entry: V, writes: Seq<(K, V)>, key: K) -> V
    decreases writes.len(),
{
    if writes.len() == 0 {
        entry
    } else {
        let last = writes.last();
        if last.0 == key { last.1 }
        else { replay_sequential_cell(entry, writes.drop_last(), key) }
    }
}

proof fn replay_fold_equivalence<K, V>(entry: V, writes: Seq<(K, V)>, key: K)
    ensures replay_sequential_cell(entry, writes, key)
        == replay_overlay(entry, replay_last_write(writes, key)),
    decreases writes.len(),
{
    if writes.len() > 0 {
        if writes.last().0 != key {
            replay_fold_equivalence(entry, writes.drop_last(), key);
        }
    }
}

// Equal externally observed entry values are sufficient for a cell read
// after any prefix with shared internal writes; untouched cells need not agree.
proof fn replay_prefix_read_agreement<K, V>(
    source: V, alternate: V, writes: Seq<(K, V)>, key: K,
)
    requires replay_last_write(writes, key).is_some() || source == alternate,
    ensures replay_sequential_cell(source, writes, key)
        == replay_sequential_cell(alternate, writes, key),
{
    replay_fold_equivalence(source, writes, key);
    replay_fold_equivalence(alternate, writes, key);
    let last = replay_last_write(writes, key);
    match last {
        Some(_) => {},
        None => { assert(source == alternate); },
    }
}

// A relative output delta composes by concatenation and reverses by
// removing exactly its own suffix. No absolute source index is required.
proof fn replay_output_composition<T>(prefix: Seq<T>, first: Seq<T>, second: Seq<T>)
    ensures
        (prefix + first) + second =~= prefix + (first + second),
        ((prefix + first) + second).take(prefix.len() as int) =~= prefix,
{
    let left = (prefix + first) + second;
    let right = prefix + (first + second);
    assert(left.len() == right.len());
    assert forall |i: int| 0 <= i < left.len() implies left[i] == right[i] by {
        if i < prefix.len() {} else if i < prefix.len() + first.len() {} else {}
    }
    assert(left =~= right);
    let restored = left.take(prefix.len() as int);
    assert(restored.len() == prefix.len());
    assert forall |i: int| 0 <= i < restored.len() implies restored[i] == prefix[i] by {}
    assert(restored =~= prefix);
}

// Event stream is flattened in production order: reads before writes for each template.
// true = write, false = read. Location and payload are universally quantified.
spec fn replay_summary<K,V>(events: Seq<(K,bool,V)>) -> (Map<K,V>, Map<K,V>)
    decreases events.len(),
{
    if events.len() == 0 {
        (Map::empty(), Map::empty())
    } else {
        let (deps, writes) = replay_summary(events.drop_last());
        let e = events.last();
        if e.1 {
            (deps, writes.insert(e.0, e.2))
        } else if !writes.dom().contains(e.0) && !deps.dom().contains(e.0) {
            (deps.insert(e.0, e.2), writes)
        } else {
            (deps, writes)
        }
    }
}

spec fn replay_fresh_map<K,V>(entry: Map<K,V>, events: Seq<(K,bool,V)>) -> Map<K,V>
    decreases events.len(),
{
    if events.len() == 0 { entry }
    else {
        let prev = replay_fresh_map(entry, events.drop_last());
        let e = events.last();
        if e.1 { prev.insert(e.0, e.2) } else { prev }
    }
}

spec fn replay_agrees<K,V>(entry: Map<K,V>, deps: Map<K,V>) -> bool {
    forall |k: K| #[trigger] deps.dom().contains(k) ==>
        entry.dom().contains(k) && entry[k] == deps[k]
}

spec fn replay_valid_trace<K,V>(entry: Map<K,V>, events: Seq<(K,bool,V)>) -> bool
    decreases events.len(),
{
    if events.len() == 0 { true }
    else {
        let prev = events.drop_last();
        let e = events.last();
        let state = replay_fresh_map(entry, prev);
        replay_valid_trace(entry, prev)
            && (e.1 || (state.dom().contains(e.0) && state[e.0] == e.2))
    }
}

// One-step refinement of the first-read/last-write recurrence at a location.
proof fn replay_summary_prefix<K,V>(events: Seq<(K,bool,V)>, key: K)
    requires events.len() > 0,
    ensures
        replay_summary(events.drop_last()).0.dom().contains(key) ==>
            replay_summary(events).0.dom().contains(key)
            && replay_summary(events).0[key] == replay_summary(events.drop_last()).0[key],
{
    let (deps, writes) = replay_summary(events.drop_last());
    let e = events.last();
    if e.1 {} else if !writes.dom().contains(e.0) && !deps.dom().contains(e.0) {
        if deps.dom().contains(key) {
            assert(key != e.0);
        }
    }
}

// Sequential state and the recorded write overlay agree at every location.
proof fn replay_map_overlay<K,V>(entry: Map<K,V>, events: Seq<(K,bool,V)>, key: K)
    ensures
        if replay_summary(events).1.dom().contains(key) {
            replay_fresh_map(entry, events).dom().contains(key)
            && replay_fresh_map(entry, events)[key] == replay_summary(events).1[key]
        } else {
            replay_fresh_map(entry, events).dom().contains(key) == entry.dom().contains(key)
            && (entry.dom().contains(key) ==> replay_fresh_map(entry, events)[key] == entry[key])
        },
    decreases events.len(),
{
    if events.len() > 0 {
        let prev = events.drop_last();
        let e = events.last();
        replay_map_overlay(entry, prev, key);
        if e.1 {
            if key == e.0 {} else {}
        }
    }
}

// Recorded entry dependencies are observations of the actual initial state.
proof fn replay_source_dependencies<K,V>(entry: Map<K,V>, events: Seq<(K,bool,V)>)
    requires replay_valid_trace(entry, events),
    ensures replay_agrees(entry, replay_summary(events).0),
    decreases events.len(),
{
    if events.len() > 0 {
        let prev = events.drop_last();
        let e = events.last();
        let (deps,writes) = replay_summary(prev);
        replay_source_dependencies(entry, prev);
        if !e.1 && !writes.dom().contains(e.0) && !deps.dom().contains(e.0) {
            replay_map_overlay(entry, prev, e.0);
            assert(entry.dom().contains(e.0) && entry[e.0] == e.2);
        }
        let current = replay_summary(events).0;
        assert forall |k: K| #[trigger] current.dom().contains(k) implies
            entry.dom().contains(k) && entry[k] == current[k] by {
            if !e.1 && !writes.dom().contains(e.0) && !deps.dom().contains(e.0) && k == e.0 {
            } else {
                assert(deps.dom().contains(k));
                assert(entry.dom().contains(k) && entry[k] == deps[k]);
            }
        }
    }
}

// Agreement on final entry footprint implies agreement on every prefix footprint.
proof fn replay_agreement_prefix<K,V>(alternate: Map<K,V>, events: Seq<(K,bool,V)>)
    requires events.len() > 0, replay_agrees(alternate, replay_summary(events).0),
    ensures replay_agrees(alternate, replay_summary(events.drop_last()).0),
{
    let prior = replay_summary(events.drop_last()).0;
    let current = replay_summary(events).0;
    assert forall |k: K| #[trigger] prior.dom().contains(k) implies
        alternate.dom().contains(k) && alternate[k] == prior[k] by {
        replay_summary_prefix(events,k);
        assert(current.dom().contains(k));
        assert(alternate.dom().contains(k) && alternate[k] == current[k]);
    }
}

// Every read of the entire recorded stream remains valid on an alternate entry.
proof fn replay_trace_substitution<K,V>(
    source: Map<K,V>, alternate: Map<K,V>, events: Seq<(K,bool,V)>,
)
    requires replay_valid_trace(source, events), replay_agrees(alternate, replay_summary(events).0),
    ensures replay_valid_trace(alternate, events),
    decreases events.len(),
{
    if events.len() > 0 {
        let prev = events.drop_last();
        let e = events.last();
        let (deps,writes) = replay_summary(prev);
        replay_agreement_prefix(alternate, events);
        replay_trace_substitution(source, alternate, prev);
        if !e.1 {
            replay_map_overlay(source, prev, e.0);
            replay_map_overlay(alternate, prev, e.0);
            if writes.dom().contains(e.0) {
                assert(writes[e.0] == e.2);
            } else {
                replay_source_dependencies(source, prev);
                assert(source.dom().contains(e.0) && source[e.0] == e.2);
                if deps.dom().contains(e.0) {
                    assert(deps[e.0] == e.2);
                }
                let current = replay_summary(events).0;
                assert(current.dom().contains(e.0) && current[e.0] == e.2);
                assert(alternate.dom().contains(e.0) && alternate[e.0] == e.2);
            }
            let state = replay_fresh_map(alternate, prev);
            assert(state.dom().contains(e.0) && state[e.0] == e.2);
        }
    }
}

// Last-write overlay changes only locations written in the trace.
proof fn replay_unwritten_frame<K,V>(entry: Map<K,V>, events: Seq<(K,bool,V)>, key: K)
    requires !replay_summary(events).1.dom().contains(key),
    ensures
        replay_fresh_map(entry,events).dom().contains(key) == entry.dom().contains(key),
        entry.dom().contains(key) ==> replay_fresh_map(entry,events)[key] == entry[key],
{
    replay_map_overlay(entry, events, key);
}

// Full map-level replay theorem, conditional only on trace validity and footprint agreement.
// No opcode determinism, storage representation or adapter correspondence is inferred.
proof fn replay_map_theorem<K,V>(
    source: Map<K,V>, alternate: Map<K,V>, events: Seq<(K,bool,V)>, key: K,
)
    requires replay_valid_trace(source,events), replay_agrees(alternate,replay_summary(events).0),
    ensures
        replay_valid_trace(alternate,events),
        if replay_summary(events).1.dom().contains(key) {
            replay_fresh_map(alternate,events).dom().contains(key)
            && replay_fresh_map(alternate,events)[key] == replay_summary(events).1[key]
        } else {
            replay_fresh_map(alternate,events).dom().contains(key) == alternate.dom().contains(key)
            && (alternate.dom().contains(key) ==>
                replay_fresh_map(alternate,events)[key] == alternate[key])
        },
{
    replay_trace_substitution(source,alternate,events);
    replay_map_overlay(alternate,events,key);
}
"""


def extract_effects(source, names, contracts):
    out = []
    for name in names:
        pat = rf"(?m)^fn {name}(<T>)?\((.*?)\)(?: -> ([^\n]+?))? \{{\n(.*?)\n\}}"
        found = list(re.finditer(pat, source, re.S))
        if len(found) != 1:
            raise ValueError(f"state source inventory drift: {name}")
        generic, args, result, body = found[0].groups()
        if re.search(r"\b(assume|admit|axiom|external_body|trusted|unsafe|proof|spec)\b|#|!\s*\(", body):
            raise ValueError(f"unsupported state proof source: {name}")
        generic = generic or ""
        if name in ("consume_tape_cursor", "record_tape_cursor"):
            if args.count("Value") != 1:
                raise ValueError("cursor payload signature drift")
            generic = "<I, R>"
            args = args.replace("Value", "Value<I, R>")
        if name in ("read_control_bool", "execute_control"):
            if args.count("Value") != 2 or args.count("&Instr") != (1 if name == "execute_control" else 0):
                raise ValueError("control signature drift")
            generic = "<I, R>"
            args = args.replace("Value", "Value<I, R>").replace("&Instr", "&Instr<Value<I, R>>")
        if name in ("scalar_copy", "scalar_plan", "execute_fixed"):
            generic = "<I, R>"
            args = args.replace("Value", "Value<I, R>").replace("&Instr", "&Instr<Value<I, R>>")
            result = result.replace("Value", "Value<I, R>")
        pre, post = contracts[name]
        signature = f"pub(crate) fn {name}{generic}({args})"
        if result is not None:
            signature += f" -> (out: {result})"
        hints = ""
        if name == "branch_right":
            hints = """    proof {
        assert((((key & ((1u32 << bit) as u32)) as u32) != 0)
            == ((((key >> bit) as u32) & 1u32) == 1u32)) by(bit_vector)
            requires bit < 32 { }
    }
"""
        out.append(signature + "\n"
                   + (f"    requires {pre}\n" if pre else "")
                   + f"    ensures {post}\n{{\n" + hints + body + "\n}")
    return "\n\n".join(out)


def effect_mutation(generated, name, mutations):
    old, new = mutations[name]
    def mutate(body):
        if body.count(old) != 1:
            raise ValueError(f"state mutation site drift: {name}")
        return body.replace(old, new)
    return body_only(generated, name, mutate)


def location_decl(ref):
    actual = declaration(ref, "Location")
    if actual != "pub enum Location {\n    Register(u32),\n    Heap(u32),\n    Cursor,\n}":
        raise ValueError("Location declaration drift")
    return actual


def verify_store(args, out, manifest, save):
    source = (ROOT / STORE).read_text()
    for call in ("!branch_right(key, 31 - depth)", "let right = branch_right(key, 31 - depth)",
                 "right_prefix(key, 31 - depth)",
                 "!patch_output_fits(self.output_len as usize, emitted.len(), MAX_OUTPUT)",
                 "patch_payload(*bytes, previous, replacement)",
                 "next.registers.patch_dense_cell(", "next.output.patch_dense_cell("):
        if source.count(call) != 1:
            raise ValueError(f"trie routing caller drift: {call}")
    if len(re.findall(r"next\s*\.heap\s*\.patch_cell\(",source)) != 1:
        raise ValueError("sparse patch caller drift")
    names = list(STORE_CONTRACTS)
    generated = ("use vstd::prelude::*;\nverus! {\n"
                 + extract_effects(source, names, STORE_CONTRACTS) + "\n}\n")
    target = out / "storage_production.rs"
    target.write_text(generated)
    ev = {"generated_sha256": arithmetic.digest(target.read_bytes()), "functions": names,
          "positive": "NOT_RUN", "mutations": {}}
    manifest["engines"]["storage-routing"] = ev
    save()
    code, log = arithmetic.verify(args.verus.resolve(), target, out / "storage_positive.log")
    if code or not re.search(r"verification results::\s*5 verified,\s*0 errors", log):
        ev["positive"] = "FAIL"
        save()
        raise SystemExit("storage routing proof failed or count drift")
    ev["positive"] = "PASS"
    save()
    for name in names:
        mutant = out / f"storage_mutant_{name}.rs"
        mutant.write_text(effect_mutation(generated, name, STORE_MUTATIONS))
        code, log = arithmetic.verify(args.verus.resolve(), mutant, out / f"storage_mutant_{name}.log")
        passed = (code != 0 and "postcondition" in log.lower()
                  and re.search(r"verification results::\s*4 verified,\s*1 errors", log))
        ev["mutations"][name] = "REJECTED" if passed else "FAIL"
        save()
        if not passed:
            raise SystemExit(f"storage mutation not rejected: {name}")




EXACT = "crates/janus-exact/src/lib.rs"
EXACT_CONTRACTS = {
    "valid_bit_limit": ("", "out == (0 < max_bits && max_bits <= MAX_BITS),"),
    "within_work_budget": ("",
        "out == (spec_width(a) * spec_width(b) <= u64::MAX as int && "
        "spec_width(a) * spec_width(b) * factor as int <= max_work as int),"),
}
EXACT_MUTATIONS = {
    "valid_bit_limit": ("max_bits != 0", "max_bits == 0"),
    "within_work_budget": ("work <= max_work", "work < max_work"),
}


def verify_exact_limits(args, out, manifest, save):
    source = (ROOT / EXACT).read_text()
    if source.count("pub const MAX_BITS: u64 = 1_048_576;") != 1:
        raise ValueError("exact MAX_BITS drift")
    for call in ("!valid_bit_limit(self.max_bits)",
                 "!within_work_budget(a, b, factor, self.max_work)"):
        if source.count(call) != 1:
            raise ValueError(f"exact preflight caller drift: {call}")
    names = list(EXACT_CONTRACTS)
    generated = """use vstd::prelude::*;
verus! {
pub const MAX_BITS: u64 = 1_048_576;
spec fn spec_width(n: u64) -> int {
    if n == 0 { 1 } else { n as int }
}
""" + extract_effects(source, names, EXACT_CONTRACTS) + "\n}\n"
    target = out / "exact_limits_production.rs"
    target.write_text(generated)
    ev = {"generated_sha256": arithmetic.digest(target.read_bytes()), "functions": names,
          "positive": "NOT_RUN", "mutations": {}}
    manifest["engines"]["exact-limits"] = ev
    save()
    # MAX_BITS is a checked constant obligation, not a production function.
    ev["auxiliary_obligations"] = {"checked_constant": 1}
    save()
    code, log = arithmetic.verify(args.verus.resolve(), target, out / "exact_limits_positive.log")
    if code or not re.search(r"verification results::\s*3 verified,\s*0 errors", log):
        ev["positive"] = "FAIL"
        save()
        raise SystemExit("exact limit proof failed or count drift")
    ev["positive"] = "PASS"
    save()
    for name in names:
        mutant = out / f"exact_limits_mutant_{name}.rs"
        mutant.write_text(effect_mutation(generated, name, EXACT_MUTATIONS))
        code, log = arithmetic.verify(args.verus.resolve(), mutant, out / f"exact_limits_mutant_{name}.log")
        passed = (code != 0 and "postcondition" in log.lower()
                  and re.search(r"verification results::\s*2 verified,\s*1 errors", log))
        ev["mutations"][name] = "REJECTED" if passed else "FAIL"
        save()
        if not passed:
            raise SystemExit(f"exact limit mutation not rejected: {name}")




HISTORY = "crates/janus-history/src/lib.rs"
HISTORY_CONTRACTS = {
    "delta_direction": ("", "out == (if forward { (before, after) } else { (after, before) }),"),
    "delta_replace": ("", "out == matched,\n"
        "        *final(slot) == (if matched { replacement } else { *old(slot) }),"),
    "delta_output_undo": ("", "out == (prefix as int <= old(output)@.len() && suffix_matches),\n"
        "        final(output)@ == (if out { old(output)@.take(prefix as int) } else { old(output)@ }),"),
    "delta_apply_meta": ("", "*final(pc) == next.0 && *final(cursor) == next.1\n"
        "        && *final(step) == next.2 && *final(fuel) == next.3 && *final(status) == next.4,"),
}
HISTORY_MUTATIONS = {
    "delta_direction": ("        (after, before)\n", "        (before, after)\n"),
    "delta_replace": ("*slot = replacement;", "let _ = replacement;"),
    "delta_output_undo": ("output.truncate(prefix);", "let _ = prefix;"),
    "delta_apply_meta": ("*fuel = next.3;", "*fuel = 0;"),
}

def verify_history(args, out, manifest, save):
    source = (ROOT / HISTORY).read_text()
    for token, count in (("delta_direction(", 4), ("delta_replace(", 1),
                         ("delta_output_undo(", 1), ("delta_apply_meta(", 1)):
        # Definitions have generic signatures and are not matched by these tokens.
        production = source.split("#[cfg(test)]\nmod omega_delta_tests", 1)[0]
        if production.count(token) != count:
            raise ValueError(f"history production caller missing {token}")
    names = list(HISTORY_CONTRACTS)
    generated = ("use vstd::prelude::*;\nverus! {\n"
                 + extract_effects(source, names, HISTORY_CONTRACTS) + "\n}\n")
    target = out / "history_production.rs"
    target.write_text(generated)
    ev = {"generated_sha256": arithmetic.digest(target.read_bytes()), "functions": names,
          "positive": "NOT_RUN", "mutations": {}}
    manifest["engines"]["history-delta"] = ev
    save()
    code, log = arithmetic.verify(args.verus.resolve(), target, out / "history_positive.log")
    if code or not re.search(r"verification results::\s*4 verified,\s*0 errors", log):
        ev["positive"] = "FAIL"
        save()
        raise SystemExit("history delta proof failed or count drift")
    ev["positive"] = "PASS"
    save()
    for name in names:
        mutant = out / f"history_mutant_{name}.rs"
        mutant.write_text(effect_mutation(generated, name, HISTORY_MUTATIONS))
        code, log = arithmetic.verify(args.verus.resolve(), mutant, out / f"history_mutant_{name}.log")
        passed = (code != 0 and "postcondition" in log.lower()
                  and re.search(r"verification results::\s*3 verified,\s*1 errors", log))
        ev["mutations"][name] = "REJECTED" if passed else "FAIL"
        save()
        if not passed:
            raise SystemExit(f"history mutation not rejected: {name}")




def verify_replay_composition(args, out, manifest, save):
    # This separate proof group is mathematical, not production body credit.
    # All named proofs must pass together with recursive-spec termination.
    target = out / "replay_composition.rs"
    target.write_text("use vstd::prelude::*;\nverus! {\n"
                      + REPLAY_LEMMAS + REPLAY_COMPOSITION + "\n}\n")
    proof_names = re.findall(r"(?m)^proof fn (\w+)", REPLAY_LEMMAS + REPLAY_COMPOSITION)
    recursive_specs = ["replay_last_write", "replay_sequential_cell", "replay_summary",
                       "replay_fresh_map", "replay_valid_trace"]
    if len(proof_names) != 12 or len(set(proof_names)) != 12:
        raise ValueError("replay composition proof inventory drift")
    ev = {"generated_sha256": arithmetic.digest(target.read_bytes()), "functions": [],
          "positive": "NOT_RUN", "mutations": {}, "proofs": proof_names,
          "recursive_specifications": recursive_specs, "scope": "conditional mathematical map/trace model"}
    manifest["engines"]["replay-composition"] = ev
    save()
    expected = len(proof_names) + len(recursive_specs)
    code, log = arithmetic.verify(args.verus.resolve(), target, out / "replay_composition.log")
    if code or not re.search(rf"verification results::\s*{expected} verified,\s*0 errors", log):
        ev["positive"] = "FAIL"
        save()
        raise SystemExit(f"replay composition proof failed or count drift (expected {expected})")
    ev["positive"] = "PASS"
    save()



def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verus", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    paths = [IR, REF, SCRIPT, arithmetic.SCRIPT, metadata.SCRIPT, arithmetic.PIN, STORE, EXACT, HISTORY,
             "research/omega/verify_replay_adapters.py",
             "research/omega/verify_core_history.py", "crates/janus-history/src/persistent.rs",
             "research/omega/verify_core_replay.py", "research/omega/verify_closure.py",
             "Cargo.lock", "research/omega/EXACT_DEPENDENCY_BOUNDARY.md"]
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
                "scope": "Core operation refinements, source-extracted Rust collection folds, and conditional replay/history composition; concrete caller, guest equality/clone, complete storage correspondence and full interpreter simulation remain open",
                "datatype_projection": "full actual Instr<V> and Value<I,R>, universally quantified opaque payloads; executable bodies unchanged",
                "engines": {}}
    def save():
        (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    save()
    def verify_engine(engine, crate, out, manifest, save):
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
                     + extract_guest(guest, crate) + "\n\n" + location_decl(ref) + "\n\n"
                     + (CONTROL_SPECS + fixed_specs(lib) if crate == "janus-ref" else REPLAY_LEMMAS) + "\n"
                     + extract_effects(lib, STATE_NAMES[crate], STATE_CONTRACTS) + "\n}\n")
        # Verus's generated enum projection functions require public symbols.
        # This widens visibility in the verification translation only.
        generated = generated.replace("pub(crate) enum ", "pub enum ")
        target = out / f"{engine}_production.rs"
        target.write_text(generated)
        old_names = arithmetic.FUNCTIONS + arithmetic.DISPATCH
        meta_names = metadata.NAMES[crate]
        state_names = STATE_NAMES[crate]
        for name in state_names:
            if len(re.findall(rf"\b{name}\(", lib)) < 1:
                raise ValueError(f"missing state caller: {name}")
        if crate == "janus-vm":
            production = lib.split("#[cfg(test)]", 1)[0]
            for name in ("replay_bounds", "replay_final_metadata", "replay_payload_delta",
                         "replay_heap_payload", "replay_external_read", "replay_record_cap"):
                if len(re.findall(rf"\b{name}\(", production)) != 2:
                    raise ValueError(f"replay production call-site drift: {name}")
        names = old_names + meta_names + NAMES + state_names
        # Seven derived Clone obligations; the optimized bit-vector
        # identity and two previously qualified replay lemmas are separate queries.
        # The independent replay-composition group checks the new mathematical proofs.
        expected = len(names) + 7 + (3 if engine == "optimized" else 0)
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
            elif name in state_names:
                mutant = effect_mutation(generated, name, STATE_MUTATIONS)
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
    # Each independent boundary has isolated outputs and a partial manifest.
    # A failed proof or mutation in one boundary must not prevent the others
    # from running; the aggregate still fails closed on any missing evidence.
    groups = {
        engine: (lambda dest, record, persist, engine=engine, crate=crate:
                 verify_engine(engine, crate, dest, record, persist))
        for engine, crate in arithmetic.ENGINES.items()
    }
    groups["storage-routing"] = lambda dest, record, persist: verify_store(args, dest, record, persist)
    groups["exact-limits"] = lambda dest, record, persist: verify_exact_limits(args, dest, record, persist)
    groups["history-delta"] = lambda dest, record, persist: verify_history(args, dest, record, persist)
    import verify_core_history as core_history
    groups["history-register-fold"] = lambda dest, record, persist: core_history.verify_registers(args, dest, record, persist)
    groups["history-heap-fold"] = lambda dest, record, persist: core_history.verify_heap(args, dest, record, persist)
    groups["history-output-fold"] = lambda dest, record, persist: core_history.verify_output(args, dest, record, persist)
    groups["history-publication"] = lambda dest, record, persist: core_history.verify_publication(args, dest, record, persist)
    groups["persistent-publication"] = lambda dest, record, persist: core_history.verify_persistent_publication(args, dest, record, persist)
    groups["replay-composition"] = lambda dest, record, persist: verify_replay_composition(args, dest, record, persist)
    import verify_replay_adapters as adapters
    groups["replay-recorder"] = lambda dest, record, persist: adapters.verify_recorder(args, dest, record, persist)
    groups["trie-structural"] = lambda dest, record, persist: adapters.verify_trie(args, dest, record, persist)
    groups["trie-materialization"] = lambda dest, record, persist: adapters.verify_materialization(
        args, dest, record, persist)
    summary_start = REPLAY_COMPOSITION.index("spec fn replay_summary<")
    summary_end = REPLAY_COMPOSITION.index("spec fn replay_fresh_map<", summary_start)
    summary_specs = REPLAY_COMPOSITION[summary_start:summary_end]
    groups["recorder-bridge"] = lambda dest, record, persist: adapters.verify_recorder_bridge(
        args, dest, record, persist, summary_specs)
    import verify_core_replay as core_replay
    groups["replay-expansion"] = lambda dest, record, persist: core_replay.verify_expansion(
        args, dest, record, persist)
    groups["replay-exact-payloads"] = lambda dest, record, persist: core_replay.verify_exact_payloads(
        args, dest, record, persist)
    groups["rational-refinement"] = lambda dest, record, persist: core_replay.verify_rational_refinement(
        args, dest, record, persist)
    groups["core-composition"] = lambda dest, record, persist: core_replay.verify_composition(
        args, dest, record, persist, REPLAY_LEMMAS, REPLAY_COMPOSITION, core_history.REG_SPECS,
        core_history.HEAP_SPECS)

    import verify_closure as closure
    groups["whole-patch-fold"] = lambda dest, record, persist: closure.verify_patch(args,dest,record,persist)
    groups["reference-routing"] = lambda dest, record, persist: closure.verify_routing(
        args,dest,record,persist,"reference-routing","janus-ref")
    groups["optimized-routing"] = lambda dest, record, persist: closure.verify_routing(
        args,dest,record,persist,"optimized-routing","janus-vm")
    groups["bigint-boundary"] = lambda dest, record, persist: closure.verify_bigint(args,dest,record,persist)
    groups["recorder-walk"] = lambda dest, record, persist: closure.verify_record(args,dest,record,persist)

    def run_group(name, action):
        dest = out / name
        dest.mkdir(parents=True, exist_ok=True)
        record = {"source_commit": manifest["source_commit"], "files": manifest["files"],
                  "engines": {}}
        def persist():
            (dest / "manifest.json").write_text(json.dumps(record, indent=2) + "\n")
        persist()
        error = None
        try:
            action(dest, record, persist)
        except (Exception, SystemExit) as exc:
            error = f"{type(exc).__name__}: {exc}"
        record["error"] = error
        persist()
        return record

    workers = min(4, len(groups), os.cpu_count() or 1)
    manifest["parallel_workers"] = workers
    manifest["group_errors"] = {}
    save()
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = {name: pool.submit(run_group, name, action)
                   for name, action in groups.items()}
        for name, future in futures.items():
            record = future.result()
            if set(record["engines"]) != {name}:
                manifest["group_errors"][name] = "missing or unexpected group inventory"
            if record["error"] is not None:
                manifest["group_errors"][name] = record["error"]
            manifest["engines"].update(record["engines"])
            save()
    if set(manifest["engines"]) != set(groups):
        raise SystemExit(f"incomplete proof group inventory: {manifest['group_errors']}")
    for name, ev in manifest["engines"].items():
        if (ev["positive"] != "PASS" or set(ev["mutations"]) != set(ev["functions"])
                or any(result != "REJECTED" for result in ev["mutations"].values())):
            manifest["group_errors"].setdefault(name, "incomplete positive or mutation evidence")
    save()
    if manifest["group_errors"]:
        raise SystemExit(f"OMEGA proof failures: {manifest['group_errors']}")
    total = sum(len(e["functions"]) for e in manifest["engines"].values())
    print(f"OMEGA composed: {total} production bodies verified, {total} semantic mutations rejected")


if __name__ == "__main__":
    main()
