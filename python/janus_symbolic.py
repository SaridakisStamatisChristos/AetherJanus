"""Optional Z3 proposal engine. No unchecked UNSAT or optimum becomes a certificate."""
import argparse
import json
import pathlib
import subprocess
import tempfile


def invoke(binary, *args, timeout=30):
    result = subprocess.run([binary, *map(str, args)], capture_output=True, text=True, timeout=timeout)
    if result.returncode:
        raise RuntimeError(result.stderr[:4096])
    return json.loads(result.stdout)


def solve(binary, problem, timeout_ms=10000, certificate=None):
    if not 1 <= timeout_ms <= 60000:
        raise ValueError("timeout_ms must be 1..60000")
    try:
        import z3
    except ImportError as exc:
        return dict(verdict="Unknown", reason=str(exc)[:4096])
    try:
        export = invoke(binary, "symbolic-export", problem)
        solver = z3.Optimize()
        solver.set(timeout=timeout_ms)
        solver.from_string(export["smtlib"])
        solver.minimize(z3.Int("cost"))
        solver.minimize(z3.Int("rank"))
        verdict = solver.check()
        if verdict != z3.sat:
            return dict(verdict="Unknown", solver_status=str(verdict),
                        reason="no independently checked UNSAT proof")
        model = solver.model()
        choices = [model.eval(z3.Int(f"c{i}"), model_completion=True).as_long()
                   for i in range(export["domains"])]
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp)/"choices.json"
            path.write_text(json.dumps(choices), encoding="utf-8")
            args = ["symbolic-check", problem, "--choices", path]
            if certificate is not None:
                args.extend(["--certificate", certificate])
            report = invoke(binary, *args)
        report["solver_status"] = "sat"
        report["solver_optimality_certified"] = False
        return report
    except (z3.Z3Exception, OSError, RuntimeError, subprocess.TimeoutExpired, ValueError) as exc:
        return dict(verdict="Unknown", reason=str(exc)[:4096])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("problem")
    parser.add_argument("--janus", default="janus")
    parser.add_argument("--timeout-ms", type=int, default=10000)
    parser.add_argument("--certificate")
    args = parser.parse_args()
    result = solve(args.janus, args.problem, args.timeout_ms, args.certificate)
    print(json.dumps(result))
    return 0 if result["verdict"] == "FeasibleNotProven" else 5


if __name__ == "__main__":
    raise SystemExit(main())
