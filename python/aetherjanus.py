"""Local Janus client. No guest semantics are implemented in Python."""
from __future__ import annotations

import json
import os
import subprocess
from dataclasses import dataclass
from pathlib import Path
from types import MappingProxyType
from typing import Any, Mapping, Sequence


class JanusError(RuntimeError):
    def __init__(self, code: int, message: str, report: Any = None):
        super().__init__(message)
        self.code = code
        self.report = freeze(report)


def freeze(value: Any) -> Any:
    if isinstance(value, dict):
        return MappingProxyType({k: freeze(v) for k, v in value.items()})
    if isinstance(value, list):
        return tuple(freeze(v) for v in value)
    return value


@dataclass(frozen=True)
class StateView:
    head: str
    state: Mapping[str, Any]


@dataclass(frozen=True)
class Client:
    executable: str | os.PathLike[str] = "janus"
    timeout: float | None = None
    native: bool = False

    def _invoke(self, *args: Any, accepted: Sequence[int] = (0,)) -> Any:
        argv = [*(str(a) for a in args), "--json"]
        if self.native:
            if self.timeout is not None:
                raise JanusError(2, "native calls have no subprocess timeout")
            try:
                from _aetherjanus_native import invoke
            except ImportError as exc:
                raise JanusError(3, "optional native extension not installed") from exc
            code, stdout, stderr = invoke(argv)
        else:
            try:
                result = subprocess.run(
                    [os.fspath(self.executable), *argv],
                    check=False, capture_output=True, text=True, encoding="utf-8",
                    timeout=self.timeout, shell=False,
                )
            except (OSError, subprocess.TimeoutExpired) as exc:
                raise JanusError(3, str(exc)) from exc
            code, stdout, stderr = result.returncode, result.stdout, result.stderr
        try:
            report = json.loads(stdout) if stdout.strip() else None
        except json.JSONDecodeError as exc:
            raise JanusError(3, "invalid native JSON report") from exc
        if code not in accepted:
            try:
                message = json.loads(stderr)["error"]
            except (ValueError, KeyError, TypeError):
                message = stderr.strip() or "native execution failed"
            raise JanusError(code, message, report)
        return freeze(report)

    def validate(self, program: str | Path) -> Mapping[str, Any]:
        return self._invoke("validate", program)

    def run(self, program: str | Path, archive: str | Path, *, fuel: int,
            initial: str | Path | None = None, tape: str | Path | None = None,
            engine: str = "reference") -> Mapping[str, Any]:
        args = ["run", program, "--fuel", fuel, "--out", archive, "--engine", engine]
        if initial is not None:
            args.extend(["--initial", initial])
        if tape is not None:
            args.extend(["--tape", tape])
        return self._invoke(*args)

    def inspect(self, archive: str | Path, *, branch: str = "main",
                step: int | None = None, boundary: str = "unique") -> StateView:
        args = ["inspect", archive, "--branch", branch]
        if step is not None:
            args.extend(["--step", step, "--boundary", boundary])
        result = self._invoke(*args)
        return StateView(result["head"], result["state"])

    def fork(self, archive: str | Path, *, name: str, branch: str = "main",
             step: int | None = None, boundary: str = "unique") -> Mapping[str, Any]:
        args = ["fork", archive, "--branch", branch, "--name", name]
        if step is not None:
            args.extend(["--step", step, "--boundary", boundary])
        return self._invoke(*args)

    def edit(self, archive: str | Path, *, branch: str,
             assignments: Sequence[str]) -> Mapping[str, Any]:
        args = ["edit", archive, "--branch", branch]
        for assignment in assignments:
            args.extend(["--set", assignment])
        return self._invoke(*args)

    def resume(self, archive: str | Path, *, branch: str,
               engine: str = "reference") -> Mapping[str, Any]:
        return self._invoke("resume", archive, "--branch", branch, "--engine", engine)

    def compare(self, archive: str | Path, *, left: str, right: str) -> Mapping[str, Any]:
        return self._invoke("compare", archive, "--left", left, "--right", right)

    def explain(self, archive: str | Path, *, branch: str, observe: str) -> Mapping[str, Any]:
        return self._invoke("explain", archive, "--branch", branch, "--observe", observe)

    def solve(self, problem: str | Path, *, certificate: str | Path | None = None,
              engine: str = "vfr", workers: int = 1,
              max_candidates: int | None = None) -> Mapping[str, Any]:
        args = ["solve", problem, "--engine", engine, "--workers", workers]
        if certificate is not None:
            args.extend(["--certificate", certificate])
        if max_candidates is not None:
            args.extend(["--max-candidates", max_candidates])
        return self._invoke(*args, accepted=(0, 5, 6))

    def verify(self, problem: str | Path, certificate: str | Path) -> Mapping[str, Any]:
        return self._invoke("verify", problem, certificate)

    def attach_certificate(self, archive: str | Path, certificate: str | Path) -> Mapping[str, Any]:
        return self._invoke("archive", "attach", archive, certificate)

    def verify_archive(self, archive: str | Path) -> Mapping[str, Any]:
        return self._invoke("archive", "verify", archive, "--full")

    def bench(self, output: str | Path, *, seed: int = 42) -> Mapping[str, Any]:
        return self._invoke("bench", "--suite", "localized", "--seed", seed, "--output", output)
