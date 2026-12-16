"""Execute preregistered CPU experiments. No failed trial is silently discarded."""
import argparse
import json
import os
import pathlib
import platform
import statistics
import subprocess
import sys
import time

POLICIES = ["off", "exact", "footprint", "adaptive"]
KINDS = ["arithmetic", "memory", "branching"]
REGIMES = ["localized", "dense"]


def command(*args):
    return subprocess.check_output(args, text=True).strip()


def quantile(values, q):
    values = sorted(values)
    i = (len(values)-1)*q
    a = int(i)
    return values[a] + (values[min(a+1, len(values)-1)]-values[a])*(i-a)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--kind", choices=KINDS)
    args = parser.parse_args()
    out = pathlib.Path(args.output)
    out.mkdir(parents=True, exist_ok=True)
    forks, count, trials = (100, 4096, 10) if args.full else (8, 64, 1)
    metadata = dict(
        commit=command("git", "rev-parse", "HEAD"),
        rust=command("rustc", "-Vv"), cargo=command("cargo", "-V"),
        platform=platform.platform(), cpu=command("lscpu"),
        ram=pathlib.Path("/proc/meminfo").read_text(),
        python=sys.version, mode="full" if args.full else "smoke",
        forks=forks, count=count, trials=trials, cap=256,
        cache_limit_bytes=64*1024*1024, workers=1,
        seed="deterministic branch index", flags=os.environ.get("RUSTFLAGS", ""),
        build_command="cargo build --release --locked -p janus-vm --example scientific",
        trace="matched compact history; last branch expanded separately",
        process_metrics="GNU time: whole process includes untimed oracle and expansion",
        trial_timeout_seconds=180,
    )
    (out / "environment.json").write_text(json.dumps(metadata, indent=2)+"\n")
    rows = []
    kinds = [args.kind] if args.kind else KINDS
    with (out / "trials.jsonl").open("w") as log:
        for kind in kinds:
            for regime in REGIMES:
                for trial in range(-1, trials):
                    for j in range(4):
                        policy = POLICIES[(j + max(0, trial)) % 4]
                        cmd = [args.binary,kind,regime,policy,str(forks),str(count),str(trial)]
                        row = dict(kind=kind,regime=regime,policy=policy,trial=trial,command=cmd)
                        begin = time.monotonic_ns()
                        try:
                            result = subprocess.run(
                                ["/usr/bin/time","-f","PROCESS user=%U system=%S rss_kib=%M",*cmd],
                                text=True,capture_output=True,timeout=180,
                            )
                            row.update(exit_code=result.returncode,stdout=result.stdout,stderr=result.stderr)
                            if result.returncode == 0:
                                lines = [line for line in result.stdout.splitlines() if line.startswith("L3 ")]
                                if len(lines) != 1:
                                    raise ValueError("missing trial record")
                                for field in lines[0].split()[1:]:
                                    key,val=field.split("=",1)
                                    row[key]=int(val) if val.lstrip("-").isdigit() and key!="digest" else val
                                for line in result.stderr.splitlines():
                                    if line.startswith("PROCESS "):
                                        row["process_metrics"]={k:float(v) for k,v in (x.split("=") for x in line.split()[1:])}
                                row["status"]="ok"
                            else:
                                row["status"]="failed"
                        except subprocess.TimeoutExpired as e:
                            row.update(status="timeout",stdout=str(e.stdout),stderr=str(e.stderr))
                        except Exception as e:
                            row.update(status="failed",error=str(e))
                        row["process_wall_ns"]=time.monotonic_ns()-begin
                        rows.append(row)
                        log.write(json.dumps(row)+"\n")
                        log.flush()
                        print("L3 trial",kind,regime,policy,trial,row["status"],row.get("elapsed_ns"),flush=True)
    summary=[]
    complete=True
    for kind in kinds:
        for regime in REGIMES:
            groups={}
            for policy in POLICIES:
                group=[r for r in rows if r["kind"]==kind and r["regime"]==regime and r["policy"]==policy]
                measured=[r for r in group if r["trial"]>=0 and r["status"]=="ok"]
                warmup_ok=any(r["trial"]==-1 and r["status"]=="ok" for r in group)
                item=dict(kind=kind,regime=regime,policy=policy,completed=len(measured),required=trials,warmup_ok=warmup_ok)
                complete &= len(measured)==trials and warmup_ok
                if measured:
                    ns=[r["elapsed_ns"] for r in measured]
                    item.update(median_ns=statistics.median(ns),q1_ns=quantile(ns,.25),q3_ns=quantile(ns,.75),min_ns=min(ns),max_ns=max(ns),
                        median_rss_kib=statistics.median(r["process_metrics"]["rss_kib"] for r in measured),
                        median_history_logical_bytes=statistics.median(r["history_peak_bytes"] for r in measured),
                        median_reused=statistics.median(r["reused"] for r in measured))
                groups[policy]=item
            digests={r["digest"] for r in rows if r["kind"]==kind and r["regime"]==regime and r["status"]=="ok"}
            complete &= len(digests)==1
            base=groups["off"]
            for item in groups.values():
                if item["completed"]==trials and base["completed"]==trials and len(digests)==1:
                    item["speedup_vs_off"]=base["median_ns"]/item["median_ns"]
                summary.append(item)
    report=dict(complete=bool(complete),confirmatory=bool(args.full),results=summary)
    (out/"summary.json").write_text(json.dumps(report,indent=2)+"\n")
    print("L3_SUMMARY",json.dumps(report),flush=True)
    return 0 if complete else 1


if __name__=="__main__":
    raise SystemExit(main())
