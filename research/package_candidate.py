"""Create a checksummed release bundle. Never creates a tag or GitHub release."""
import hashlib
import json
import os
import pathlib
import platform
import shutil
import subprocess
import sys
import zipfile


def checked(*args):
    return subprocess.check_output(args, text=True).strip()


def main():
    root = pathlib.Path.cwd()
    commit = checked("git", "rev-parse", "HEAD")
    packages = json.loads(checked("cargo", "metadata", "--no-deps", "--locked", "--format-version", "1"))["packages"]
    version = next(p["version"] for p in packages if p["name"] == "janus-cli")
    out = root / "dist" / f"janus-candidate-{platform.system().lower()}-{platform.machine().lower()}"
    out.mkdir(parents=True, exist_ok=False)
    suffix = ".exe" if os.name == "nt" else ""
    for name in ("janus", "janus-verify"):
        binary = root/"target"/"release"/(name+suffix)
        if not binary.is_file():
            raise SystemExit(f"missing qualified binary: {binary}")
        shutil.copy2(binary, out/binary.name)
    for name in ("LICENSE", "CHANGELOG.md", "README.md", "docs/REPRODUCIBILITY.md", "research/checkpoint.json", "research/L_PREREGISTRATION.md", "research/L4_ABLATION_PROTOCOL.md", "research/L4_PRIOR_ART.md", "research/L3-results-49772930976.json"):
        target = out/name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(root/name, target)
    metadata = dict(
        commit=commit, source_tree=checked("git", "rev-parse", "HEAD^{tree}"),
        rust=checked("rustc", "-Vv"), cargo=checked("cargo", "-V"),
        platform=platform.platform(), architecture=platform.machine(),
        workflow_run=os.environ.get("GITHUB_RUN_ID"),
        workflow_job=os.environ.get("GITHUB_JOB"),
        version=version, distribution="CI-built bundle; Apache-2.0",
        requirements="locked release tests and independent CLI certificate verification succeeded before packaging",
    )
    (out/"BUILD.json").write_text(json.dumps(metadata,indent=2)+"\n",encoding="utf-8")
    files=sorted(p for p in out.rglob("*") if p.is_file())
    (out/"SHA256SUMS").write_text("".join(
        f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(out).as_posix()}\n"
        for p in files),encoding="utf-8")
    archive=out.parent/(out.name+".zip")
    with zipfile.ZipFile(archive,"w",compression=zipfile.ZIP_DEFLATED) as z:
        for p in sorted(out.rglob("*")):
            if p.is_file():
                z.write(p,p.relative_to(out).as_posix())
    source=out.parent/f"janus-source-{commit[:12]}.tar.gz"
    subprocess.run(["git","archive","--format=tar.gz",f"--prefix=janus-{commit[:12]}/",f"--output={source}","HEAD"],check=True)
    for p in (archive,source):
        print(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}")
    print("CANDIDATE",commit,platform.system(),platform.machine())
    return 0


if __name__=="__main__":
    raise SystemExit(main())
