#!/usr/bin/env python3
"""Inventory actual Charon LLBC, without treating extraction as proof."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("llbc", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    raw = args.llbc.read_bytes()
    doc = json.loads(raw)
    t = doc["translated"]
    functions = t["fun_decls"]
    ok = [e["Ok"] for e in functions if e and "Ok" in e]
    local = [e for e in ok if e["item_meta"]["is_local"]]

    def body_kind(e):
        b = e["body"]
        if isinstance(b, str):
            return b
        if not isinstance(b, dict) or len(b) != 1:
            raise ValueError("unexpected LLBC body representation")
        return next(iter(b))

    def other(kind):
        decls = t[kind]
        good = [e["Ok"] for e in decls if e and "Ok" in e]
        return {"entries": len(decls), "successful": len(good),
                "local_successful": sum(e["item_meta"]["is_local"] for e in good)}

    report = {
        "charon_version": doc["charon_version"], "crate": t["crate_name"],
        "preset": t["preset"], "has_errors": doc["has_errors"],
        "llbc_sha256": hashlib.sha256(raw).hexdigest(),
        "llbc_bytes": len(raw), "function_entries": len(functions),
        "successful": len(ok), "local_successful": len(local),
        "body_kinds": dict(Counter(body_kind(e) for e in ok)),
        "local_body_kinds": dict(Counter(body_kind(e) for e in local)),
        "unsuccessful_reasons": dict(Counter(
            str(e.get("Err", {}).get("reason", "other")) if e else "null"
            for e in functions if not e or "Ok" not in e)),
        "other_declarations": {k: other(k) for k in (
            "type_decls", "trait_decls", "trait_impls", "global_decls")},
        "qualification": "extraction inventory only; no implementation proof credit",
    }
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, indent=2, sort_keys=True))
    if doc["has_errors"] or not local:
        raise SystemExit("extraction errors or missing local declarations")


if __name__ == "__main__":
    main()
