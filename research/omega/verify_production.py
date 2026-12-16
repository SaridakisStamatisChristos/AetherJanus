#!/usr/bin/env python3
"""Verify production bodies verbatim; insert only deductive contracts."""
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
FUNCTIONS = [(op, ty) for op in ("add", "sub") for ty in ("u64", "i64")]
HEADER = "// Production scalar helpers. Verification inserts contracts into these exact bodies."


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def extract(source):
    pattern = r"pub\(crate\) fn checked_(add|sub)_(u64|i64)\(a: \2, b: \2\) -> Option<\2> \{\n(.*?)\n\}"
    rest = source.removeprefix(HEADER).strip()
    found = list(re.finditer(pattern, rest, re.S))
    if [m.group(1, 2) for m in found] != FUNCTIONS:
        raise ValueError("unexpected source function inventory")
    if rest != "\n\n".join(m.group(0) for m in found):
        raise ValueError("unexpected source outside function bodies")
    output = []
    for m in found:
        op, ty, body = m.groups()
        if re.search(r"\b(assume|admit|axiom|external_body|trusted|unsafe|proof|spec)\b|#|!", body):
            raise ValueError("unsupported proof or conditional source")
        lower = "0" if ty == "u64" else "i64::MIN as int"
        upper = f"{ty}::MAX as int"
        sign = "+" if op == "add" else "-"
        total = f"(a as int {sign} b as int)"
        contract = (
            f"pub(crate) fn checked_{op}_{ty}(a: {ty}, b: {ty}) -> (out: Option<{ty}>)\n"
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


def mutate(generated, op, ty):
    # Change exactly one function body; preserve its contract and all other functions.
    start = generated.index(f"pub(crate) fn checked_{op}_{ty}(")
    end = generated.index("\n}", start) + 2
    function = generated[start:end]
    body_start = function.index("\n{\n") + 3
    mutant = function[:body_start] + "    Some(a)\n}"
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
        paths.extend(f"crates/{crate}/src/{name}.rs" for name in ("fixed_width", "lib"))
    for path in paths:
        if (ROOT / path).read_bytes() != git("show", "HEAD:" + path):
            raise ValueError(f"uncommitted source drift: {path}")
    manifest = {
        "source_commit": git("rev-parse", "HEAD").decode().strip(),
        "files": {p: digest((ROOT / p).read_bytes()) for p in paths},
        "scope": {k: [f"checked_{op}_{ty}" for op, ty in FUNCTIONS] for k in ENGINES},
        "production_dispatch_refinement": "OPEN",
        "toolchain": json.loads((ROOT / PIN).read_text()),
        "engines": {},
    }
    def save():
        (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    save()
    for engine, crate in ENGINES.items():
        source = (ROOT / f"crates/{crate}/src/fixed_width.rs").read_text()
        dispatch = (ROOT / f"crates/{crate}/src/lib.rs").read_text()
        if "mod fixed_width;" not in dispatch or any(
            f"fixed_width::checked_{op}_{ty}" not in dispatch for op, ty in FUNCTIONS
        ):
            raise ValueError("production dispatch link missing")
        generated = extract(source)
        positive = out / f"{engine}_production.rs"
        positive.write_text(generated, encoding="utf-8")
        evidence = {"generated_sha256": digest(positive.read_bytes()),
                    "positive": "NOT_RUN", "mutations": {}}
        manifest["engines"][engine] = evidence
        save()
        code, log = verify(args.verus.resolve(), positive, out / f"{engine}_positive.log")
        if code != 0 or not re.search(r"verification results::\s*4 verified,\s*0 errors", log):
            evidence["positive"] = "FAIL"
            save()
            raise SystemExit(f"{engine} positive proof failed or unexpected proof count")
        evidence["positive"] = "PASS"
        save()
        for op, ty in FUNCTIONS:
            key = f"{op}_{ty}"
            mutant = out / f"{engine}_mutant_{key}.rs"
            mutant.write_text(mutate(generated, op, ty), encoding="utf-8")
            code, log = verify(args.verus.resolve(), mutant, out / f"{engine}_mutant_{key}.log")
            rejected = (code != 0 and "postcondition" in log.lower()
                        and re.search(r"verification results::\s*3 verified,\s*[1-9]\d* errors", log))
            evidence["mutations"][key] = "REJECTED" if rejected else "FAIL"
            save()
            if not rejected:
                raise SystemExit(f"mutation {engine}/{key} did not fail a postcondition")
    print("OMEGA production scalar proofs and eight semantic mutations checked")


if __name__ == "__main__":
    main()
