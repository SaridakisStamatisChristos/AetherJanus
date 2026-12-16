#!/usr/bin/env python3
"""Verify verbatim production scalar and dispatch bodies with explicit contracts."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
PIN = "research/omega/toolchain.json"
SCRIPT = "research/omega/verify_production.py"
ENGINES = {"optimized": "janus-vm", "reference": "janus-ref"}
OPS = ("add", "sub", "mul", "div", "rem")
TYPES = ("u64", "i64")
FUNCTIONS = [f"checked_{op}_{ty}" for op in OPS for ty in TYPES]
DISPATCH = [f"arithmetic_{ty}" for ty in TYPES]
HEADER = "// Production scalar helpers. Verification inserts contracts into these exact bodies."
ENUMS = """#[derive(Clone, Copy)]
pub(crate) enum Arithmetic {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

pub(crate) enum ArithmeticFault {
    DivideByZero,
    Overflow,
}"""


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def scalar_contract(op, ty):
    a, b = "a as int", "b as int"
    if op in ("add", "sub", "mul"):
        sign = {"add": "+", "sub": "-", "mul": "*"}[op]
        total = f"({a} {sign} {b})"
        lower = "0" if ty == "u64" else "i64::MIN as int"
        upper = f"{ty}::MAX as int"
        return (f"if {total} < {lower} || {total} > {upper} {{ None }} "
                f"else {{ Some({total} as {ty}) }}")
    invalid = "b == 0" + (" || (a == i64::MIN && b == -1)" if ty == "i64" else "")
    if ty == "i64":
        total = f"rust_{op}({a}, {b})"
    else:
        sign = "/" if op == "div" else "%"
        total = f"({a} {sign} {b})"
    return f"if {invalid} {{ None }} else {{ Some({total} as {ty}) }}"


def multiplication_hint(name):
    # These are checked ghost proof statements only; the Rust body below is
    # untouched. In particular no widening arithmetic operation is trusted.
    if name == "checked_mul_u64":
        return """    proof {
        lemma_mul_upper_bound(a as int, u64::MAX as int, b as int, u64::MAX as int);
        lemma_mul_nonnegative(a as int, b as int);
        assert((a as int) * (b as int) <= u128::MAX as int);
    }
"""
    if name == "checked_mul_i64":
        return """    proof {
        let x = a as int;
        let y = b as int;
        let ax = if x < 0 { -x } else { x };
        let ay = if y < 0 { -y } else { y };
        let m = -(i64::MIN as int);
        lemma_mul_upper_bound(ax, m, ay, m);
        lemma_mul_nonnegative(ax, ay);
        lemma_mul_unary_negation(x, y);
        lemma_mul_cancels_negatives(x, y);
        if x < 0 {
            if y < 0 {
                assert(x * y == ax * ay);
            } else {
                assert(x * y == -(ax * ay));
            }
        } else if y < 0 {
            assert(x * y == -(ax * ay));
        } else {
            assert(x * y == ax * ay);
        }
        assert(i128::MIN as int <= x * y <= i128::MAX as int);
    }
"""
    return ""


def extract(source, engine):
    prefix = HEADER + "\n" + ENUMS + "\n\n"
    if not source.startswith(prefix):
        raise ValueError("unexpected source enums/header")
    rest = source[len(prefix):].strip()
    pattern = (r"pub\(crate\) fn (checked_(add|sub|mul|div|rem)_(u64|i64))"
               r"\(a: \3, b: \3\) -> Option<\3> \{\n(.*?)\n\}"
               r"|pub\(crate\) fn (arithmetic_(u64|i64))"
               r"\(op: Arithmetic, a: \6, b: \6\) -> Result<\6, ArithmeticFault> \{\n(.*?)\n\}")
    found = list(re.finditer(pattern, rest, re.S))
    if [m.group(1) or m.group(5) for m in found] != FUNCTIONS + DISPATCH:
        raise ValueError("unexpected source function inventory")
    if rest != "\n\n".join(m.group(0) for m in found):
        raise ValueError("unexpected source outside function bodies")
    output = [ENUMS]
    # The spec is independent of the executable bodies. Every function has a
    # total result contract, with distinct zero-divisor and overflow outcomes.
    for ty in TYPES:
        for op in OPS:
            output.append(f"spec fn spec_{op}_{ty}(a: {ty}, b: {ty}) -> Option<{ty}> {{\n"
                          f"    {scalar_contract(op, ty)}\n}}")
        output.append(f"spec fn spec_arithmetic_{ty}(op: Arithmetic, a: {ty}, b: {ty}) "
                      f"-> Result<{ty}, ArithmeticFault> {{\n"
                      "    match op {\n" + "\n".join(
                          f"        Arithmetic::{op.title()} => "
                          + ("if b == 0 { Err(ArithmeticFault::DivideByZero) } else { " if op in ("div", "rem") else "")
                          + f"match spec_{op}_{ty}(a, b) {{ Some(v) => Ok(v), None => Err(ArithmeticFault::Overflow) }}"
                          + (" }" if op in ("div", "rem") else "") + ","
                          for op in OPS) + "\n    }\n}")
    for m in found:
        if m.group(1):
            name, op, ty, body = m.group(1, 2, 3, 4)
            args = f"a: {ty}, b: {ty}"
            result = f"Option<{ty}>"
            spec = f"spec_{op}_{ty}(a, b)"
        else:
            name, ty, body = m.group(5, 6, 7)
            args = f"op: Arithmetic, a: {ty}, b: {ty}"
            result = f"Result<{ty}, ArithmeticFault>"
            spec = f"spec_arithmetic_{ty}(op, a, b)"
        if re.search(r"\b(assume|admit|axiom|external_body|trusted|unsafe|proof|spec)\b|#|!", body):
            raise ValueError("unsupported proof or conditional source")
        hints = multiplication_hint(name) if engine == "optimized" else ""
        output.append(f"pub(crate) fn {name}({args}) -> (out: {result})\n"
                      f"    ensures out == {spec},\n"
                      "{\n" + hints + body + "\n}")
    return ("use vstd::prelude::*;\n"
            "use vstd::arithmetic::div_mod::{rust_div, rust_rem};\n"
            "use vstd::arithmetic::mul::*;\n"
            "verus! {\n" + "\n\n".join(output) + "\n}\n")


def verify(verus, path, log):
    command = [str(verus), "--no-cheating", "--crate-type=lib", str(path)]
    p = subprocess.run(command, cwd=path.parent, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True, timeout=300)
    log.write_text(p.stdout, encoding="utf-8")
    print(p.stdout, end="")
    return p.returncode, p.stdout


def mutate(generated, name):
    start = generated.index(f"pub(crate) fn {name}(")
    end = generated.index("\n}", start) + 2
    function = generated[start:end]
    body_start = function.index("\n{\n") + 3
    mutant = function[:body_start] + ("    Ok(a)\n}" if name in DISPATCH else "    Some(a)\n}")
    if mutant == function:
        raise ValueError("mutation did not alter body")
    return generated[:start] + mutant + generated[end:]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verus", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    paths = [PIN, SCRIPT]
    for crate in ENGINES.values():
        paths.extend(f"crates/{crate}/src/{name}.rs" for name in ("fixed_width", "lib", "guest_ops"))
    for path in paths:
        if (ROOT / path).read_bytes() != git("show", "HEAD:" + path):
            raise ValueError(f"uncommitted source drift: {path}")
    manifest = {
        "source_commit": git("rev-parse", "HEAD").decode().strip(),
        "files": {p: digest((ROOT / p).read_bytes()) for p in paths},
        "scope": {k: FUNCTIONS + DISPATCH for k in ENGINES},
        "production_dispatch_refinement": "typed scalar dispatch only; guest instruction and state adapters OPEN",
        "toolchain": json.loads((ROOT / PIN).read_text()),
        "engines": {},
    }
    def save():
        (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    save()
    count = len(FUNCTIONS + DISPATCH)
    # Verus also verifies the derived Clone implementation on Arithmetic.
    expected_positive = count + 1
    for engine, crate in ENGINES.items():
        source = (ROOT / f"crates/{crate}/src/fixed_width.rs").read_text()
        dispatch = (ROOT / f"crates/{crate}/src/lib.rs").read_text()
        guest = (ROOT / f"crates/{crate}/src/guest_ops.rs").read_text()
        if ("mod fixed_width;" not in dispatch or "mod guest_ops;" not in dispatch
                or "guest_ops::binary_value(" not in dispatch
                or "use crate::fixed_width::{arithmetic_i64, arithmetic_u64, Arithmetic};" not in guest
                or any(f"{name}(" not in guest for name in DISPATCH)):
            raise ValueError("production dispatch link missing")
        generated = extract(source, engine)
        positive = out / f"{engine}_production.rs"
        positive.write_text(generated, encoding="utf-8")
        evidence = {"generated_sha256": digest(positive.read_bytes()),
                    "positive": "NOT_RUN", "mutations": {}}
        manifest["engines"][engine] = evidence
        save()
        code, log = verify(args.verus.resolve(), positive, out / f"{engine}_positive.log")
        if code != 0 or not re.search(rf"verification results::\s*{expected_positive} verified,\s*0 errors", log):
            evidence["positive"] = "FAIL"
            save()
            raise SystemExit(f"{engine} positive proof failed or unexpected proof count")
        evidence["positive"] = "PASS"
        save()
        for name in FUNCTIONS + DISPATCH:
            mutant = out / f"{engine}_mutant_{name}.rs"
            mutant.write_text(mutate(generated, name), encoding="utf-8")
            code, log = verify(args.verus.resolve(), mutant, out / f"{engine}_mutant_{name}.log")
            rejected = (code != 0 and "postcondition" in log.lower()
                        and re.search(r"verification results::\s*\d+ verified,\s*[1-9]\d* errors", log))
            evidence["mutations"][name] = "REJECTED" if rejected else "FAIL"
            save()
            if not rejected:
                raise SystemExit(f"mutation {engine}/{name} did not fail a postcondition")
    print(f"OMEGA production scalar/dispatch proofs and {2 * count} semantic mutations checked")


if __name__ == "__main__":
    main()
