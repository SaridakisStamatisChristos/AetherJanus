#!/usr/bin/env python3
"""Verify production metadata functions, using exact production enum definitions.

Only non-executable serialization/debug/equality derive metadata is omitted from
the datatype declarations. The production function bodies are copied verbatim.
No guest state, value, or storage model is substituted.
"""
import argparse
import json
from pathlib import Path
import re

from verify_production import ROOT, digest, git, verify

SCRIPT = "research/omega/verify_metadata.py"
REF = "crates/janus-ref/src/lib.rs"
CONTRACTS = {
    "fixed_fault": "match e { ArithmeticFault::DivideByZero => Fault::DivideByZero, ArithmeticFault::Overflow => Fault::Overflow }",
    "finish": """if fuel == 0 { Err(Error::Invariant) }
        else if step == u64::MAX { Err(Error::Limit) }
        else { Ok((spec_pc(pc, next_pc, intrinsic), (step as int + 1) as u64,
            (fuel as int - 1) as u64, spec_status(intrinsic, fuel))) }""",
    "select_pc": "spec_pc(pc, proposed, intrinsic)",
    "advance": """if fuel == 0 { Err(Error::Invariant) }
        else if step == u64::MAX { Err(Error::Limit) }
        else { Ok(((step as int + 1) as u64, (fuel as int - 1) as u64,
            spec_status(intrinsic, fuel))) }""",
}
SPECS = """spec fn spec_pc(pc: u32, proposed: u32, intrinsic: Status) -> u32 {
    if intrinsic == Status::Running { proposed } else { pc }
}

spec fn spec_status(intrinsic: Status, original_fuel: u64) -> Status {
    if intrinsic == Status::Running && original_fuel == 1 {
        Status::FuelExhausted
    } else {
        intrinsic
    }
}"""
NAMES = {"janus-ref": ["fixed_fault", "finish"],
         "janus-vm": ["fixed_fault", "select_pc", "advance"]}
MUTATIONS = {
    "fixed_fault": ("ArithmeticFault::DivideByZero => Fault::DivideByZero",
                    "ArithmeticFault::DivideByZero => Fault::Overflow"),
    "finish": ("Ok((next_pc, step, fuel, status))", "Ok((pc, step, fuel, status))"),
    "select_pc": ("Status::Running => proposed", "Status::Running => pc"),
    "advance": ("Status::Running if fuel == 0 => Status::FuelExhausted",
                "Status::Running if fuel == 0 => Status::Running"),
}
# Fail closed on changes to the complete declarations. Only derives irrelevant
# to these functions are removed; the same enum variants are used in Rust.
EXPECTED = {
    "Fault": ["Overflow", "DivideByZero", "InvalidShift", "Address", "TapeExhausted", "TapeMismatch"],
    "Status": ["Running", "Halted", "Fault(Fault)", "AssertFailed", "FuelExhausted"],
    "Error": ["InvalidInitial", "Limit", "Invariant", "Terminal"],
    "ArithmeticFault": ["DivideByZero", "Overflow"],
}


def enum_decl(source, name):
    pat = rf"pub(?:\(crate\))? enum {name} \{{\n(.*?)\n\}}"
    found = list(re.finditer(pat, source, re.S))
    if len(found) != 1:
        raise ValueError(f"unexpected enum {name}")
    m = found[0]
    variants = [v.strip().removesuffix(",") for v in m.group(1).splitlines()]
    if variants != EXPECTED[name]:
        raise ValueError(f"enum inventory drift: {name}")
    # Fault and Status are Copy in actual Rust; preserve that property.
    if name in ("Fault", "Status"):
        before = source[:m.start()].splitlines()[-1]
        if "Copy" not in before:
            raise ValueError(f"missing production Copy derive: {name}")
        return "#[derive(Clone, Copy)]\n" + m.group(0)
    return m.group(0)


def extract(source, crate, declarations):
    imports = ("use crate::fixed_width::ArithmeticFault;\n"
               + ("use crate::{Error, Fault, Status};\n" if crate == "janus-ref"
                  else "use janus_ref::{Error, Fault, Status};\n"))
    if not source.startswith(imports):
        raise ValueError("unexpected import boundary")
    rest = source[len(imports):].strip()
    pat = r"pub\(crate\) fn (\w+)\((.*?)\) -> (.*?) \{\n(.*?)\n\}"
    matches = list(re.finditer(pat, rest, re.S))
    if [m.group(1) for m in matches] != NAMES[crate]:
        raise ValueError("unexpected function inventory")
    if rest != "\n\n".join(m.group(0) for m in matches):
        raise ValueError("unexpected source outside production function bodies")
    output = [declarations, SPECS]
    for m in matches:
        name, args, result, body = m.groups()
        if re.search(r"\b(assume|admit|axiom|external_body|trusted|unsafe|proof|spec)\b|#|!", body):
            raise ValueError("unsupported proof or conditional source")
        output.append(f"pub(crate) fn {name}({args}) -> (out: {result})\n"
                      f"    ensures out == ({CONTRACTS[name]}),\n"
                      "{\n" + body + "\n}")
    return "use vstd::prelude::*;\nverus! {\n" + "\n\n".join(output) + "\n}\n"


def mutate(generated, name):
    begin = generated.index(f"pub(crate) fn {name}(")
    end = generated.index("\n}", begin) + 2
    func = generated[begin:end]
    body_start = func.index("\n{\n") + 3
    contract, body = func[:body_start], func[body_start:]
    old, new = MUTATIONS[name]
    if body.count(old) != 1:
        raise ValueError(f"mutation site drift: {name}")
    return generated[:begin] + contract + body.replace(old, new) + generated[end:]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verus", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    paths = [SCRIPT, "research/omega/verify_production.py", "research/omega/toolchain.json", REF]
    for crate in NAMES:
        paths.extend(f"crates/{crate}/src/{n}.rs" for n in ("metadata", "fixed_width", "lib", "guest_ops"))
    paths = sorted(set(paths))
    for p in paths:
        if (ROOT / p).read_bytes() != git("show", "HEAD:" + p):
            raise ValueError(f"uncommitted source drift: {p}")
    source = (ROOT / REF).read_text()
    decls = "\n\n".join(enum_decl(source, n) for n in ("Fault", "Status", "Error"))
    manifest = {"source_commit": git("rev-parse", "HEAD").decode().strip(),
                "files": {p: digest((ROOT / p).read_bytes()) for p in paths},
                "scope": "metadata calculation and fault mapping; caller/state/ordered events open",
                "engines": {}}
    def save():
        (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    save()
    for crate, names in NAMES.items():
        path = ROOT / f"crates/{crate}/src"
        lib = (path / "lib.rs").read_text()
        if "mod metadata;" not in lib:
            raise ValueError("metadata module not linked")
        guest = (path / "guest_ops.rs").read_text()
        for name in names:
            if name == "fixed_fault":
                if ("use crate::metadata::fixed_fault;" not in guest
                        or "fixed_fault(" not in guest or "guest_ops::binary_value(" not in lib):
                    raise ValueError("missing fault adapter caller link")
            elif "metadata::" + name not in lib:
                raise ValueError(f"missing caller link: {name}")
        fault = enum_decl((path / "fixed_width.rs").read_text(), "ArithmeticFault")
        generated = extract((path / "metadata.rs").read_text(), crate, decls + "\n\n" + fault)
        target = out / f"{crate}_production.rs"
        target.write_text(generated)
        ev = {"generated_sha256": digest(target.read_bytes()), "positive": "NOT_RUN",
              "functions": names, "mutations": {}}
        manifest["engines"][crate] = ev
        save()
        code, log = verify(args.verus.resolve(), target, out / f"{crate}_positive.log")
        # Two derived Clone obligations (Fault and Status).
        expected = len(names) + 2
        if code or not re.search(rf"verification results::\s*{expected} verified,\s*0 errors", log):
            ev["positive"] = "FAIL"
            save()
            raise SystemExit(f"{crate} positive proof failed")
        ev["positive"] = "PASS"
        save()
        for name in names:
            m = out / f"{crate}_mutant_{name}.rs"
            m.write_text(mutate(generated, name))
            code, log = verify(args.verus.resolve(), m, out / f"{crate}_mutant_{name}.log")
            passed = (code != 0 and "postcondition" in log.lower()
                      and re.search(r"verification results::\s*\d+ verified,\s*[1-9]\d* errors", log))
            ev["mutations"][name] = "REJECTED" if passed else "FAIL"
            save()
            if not passed:
                raise SystemExit(f"mutation not rejected: {crate}/{name}")
    print("OMEGA metadata: five production bodies verified and five mutations rejected")


if __name__ == "__main__":
    main()
