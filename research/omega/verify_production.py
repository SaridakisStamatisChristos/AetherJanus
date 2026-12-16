#!/usr/bin/env python3
"""Verify production bodies verbatim; insert only deductive contracts."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
SOURCE = "crates/janus-vm/src/fixed_width.rs"
DISPATCH = "crates/janus-vm/src/lib.rs"
PIN = "research/omega/toolchain.json"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def extract(source):
    # Reject everything except the two plain functions and the fixed header.
    # No proof assumptions, cfg branches, helper calls or macros are permitted.
    pattern = r"pub\(crate\) fn checked_add_(u64|i64)\(a: \1, b: \1\) -> Option<\1> \{\n(.*?)\n\}"
    header = "// Production scalar helpers. Verification inserts contracts into these exact bodies."
    rest = source.removeprefix(header).strip()
    found = list(re.finditer(pattern, rest, re.S))
    if [m.group(1) for m in found] != ["u64", "i64"]:
        raise ValueError("unexpected source function inventory")
    if rest != "\n\n".join(m.group(0) for m in found):
        raise ValueError("unexpected source outside function bodies")
    output = []
    for m in found:
        ty, body = m.groups()
        if re.search(r"\b(assume|admit|axiom|external_body|trusted|unsafe|proof|spec)\b|#|!", body):
            raise ValueError("unsupported proof or conditional source")
        lower = "0" if ty == "u64" else "i64::MIN as int"
        upper = f"{ty}::MAX as int"
        total = "(a as int + b as int)"
        contract = (
            f"pub(crate) fn checked_add_{ty}(a: {ty}, b: {ty}) -> (out: Option<{ty}>)\n"
            "    ensures\n"
            f"        match out {{\n"
            f"            Some(v) => {lower} <= {total} && {total} <= {upper} && v as int == {total},\n"
            f"            None => {total} < {lower} || {total} > {upper},\n"
            "        },\n"
            "{\n"
        )
        output.append(contract + body + "\n}")
    return "use vstd::prelude::*;\nverus! {\n" + "\n\n".join(output) + "\n}\n"


def verify(verus, path, log):
    command = [str(verus), "--no-cheating", "--crate-type=lib", str(path)]
    p = subprocess.run(command, cwd=path.parent, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True, timeout=300)
    log.write_text(p.stdout, encoding="utf-8")
    print(p.stdout, end="")
    return p.returncode, p.stdout


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verus", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    source = (ROOT / SOURCE).read_bytes()
    dispatch = (ROOT / DISPATCH).read_bytes()
    for path in (SOURCE, DISPATCH, PIN, "research/omega/verify_production.py"):
        if (ROOT / path).read_bytes() != git("show", "HEAD:" + path):
            raise ValueError(f"uncommitted source drift: {path}")
    if b"mod fixed_width;" not in dispatch or any(
        f"fixed_width::checked_add_{ty}(a, b)".encode() not in dispatch
        for ty in ("u64", "i64")
    ):
        raise ValueError("production dispatch link missing")
    generated = extract(source.decode("utf-8"))
    positive = out / "production.rs"
    positive.write_text(generated, encoding="utf-8")
    manifest = {
        "source_commit": git("rev-parse", "HEAD").decode().strip(),
        "files": {p: digest((ROOT / p).read_bytes()) for p in
                  (SOURCE, DISPATCH, PIN, "research/omega/verify_production.py")},
        "generated_sha256": digest(positive.read_bytes()),
        "scope": ["checked_add_u64", "checked_add_i64"],
        "production_dispatch_refinement": "OPEN",
        "toolchain": json.loads((ROOT / PIN).read_text()),
        "positive": "NOT_RUN",
        "mutations": {},
    }
    def save():
        (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    save()
    code, log = verify(args.verus.resolve(), positive, out / "positive.log")
    if code != 0 or not re.search(r"verification results::\s*2 verified,\s*0 errors", log):
        manifest["positive"] = "FAIL"
        save()
        raise SystemExit("positive production proof failed or unexpected proof count")
    manifest["positive"] = "PASS"
    save()
    for ty, wide in (("u64", "u128"), ("i64", "i128")):
        old = f"let sum = a as {wide} + b as {wide};"
        if generated.count(old) != 1:
            raise ValueError("mutation site missing or ambiguous")
        mutant = out / f"mutant_{ty}.rs"
        mutant.write_text(generated.replace(old, f"let sum = a as {wide};"), encoding="utf-8")
        code, log = verify(args.verus.resolve(), mutant, out / f"mutant_{ty}.log")
        rejected = (code != 0 and "postcondition" in log.lower()
                    and re.search(r"verification results::\s*\d+ verified,\s*[1-9]\d* errors", log))
        manifest["mutations"][ty] = "REJECTED" if rejected else "FAIL"
        save()
        if not rejected:
            raise SystemExit(f"mutation {ty} did not fail a postcondition")
    print("OMEGA production scalar proof and two semantic mutations checked")


if __name__ == "__main__":
    main()
