"""Secondary reduced-size sensitivity experiment; never substitutes for primary L3."""
import argparse
import json
import pathlib
import statistics
import subprocess
import sys
import time
from scientific_trials import command, quantile

CONFIGS = [(policy, cap) for cap in (16, 64, 256, 1024) for policy in ("off", "footprint")] + [("block", 256)]
REGIMES = ("localized", "dense")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", required=True)
    parser.add_argument("--kind", choices=("arithmetic", "memory", "branching"), required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    out = pathlib.Path(args.output)
    out.mkdir(parents=True, exist_ok=True)
    env = dict(commit=command("git", "rev-parse", "HEAD"), rust=command("rustc", "-Vv"),
               cpu=command("lscpu"), ram=pathlib.Path("/proc/meminfo").read_text(),
               python=sys.version, mode="secondary", forks=32, count=1024, repetitions=3,
               configs=CONFIGS, trace="matched compact history", cache_limit=64*1024*1024)
    (out/"environment.json").write_text(json.dumps(env, indent=2)+"\n")
    rows = []
    with (out/"trials.jsonl").open("w") as log:
        for regime in REGIMES:
            for trial in range(-1, 3):
                offset = max(trial, 0)
                for policy, cap in CONFIGS[offset:]+CONFIGS[:offset]:
                    cmd = [args.binary, args.kind, regime, policy, "32", "1024", str(trial), str(cap)]
                    row = dict(kind=args.kind, regime=regime, policy=policy, cap=cap, trial=trial, command=cmd)
                    start = time.monotonic_ns()
                    try:
                        run = subprocess.run(["/usr/bin/time","-f","PROCESS user=%U system=%S rss_kib=%M",*cmd],
                                             capture_output=True,text=True,timeout=180)
                        row.update(exit_code=run.returncode,stdout=run.stdout,stderr=run.stderr)
                        if run.returncode != 0:
                            row["status"]="failed"
                        else:
                            lines=[x for x in run.stdout.splitlines() if x.startswith("L4 ")]
                            if len(lines)!=1:
                                raise ValueError("invalid result count")
                            for field in lines[0].split()[1:]:
                                k,v=field.split("=",1)
                                row[k]=int(v) if k!="digest" and v.lstrip("-").isdigit() else v
                            proc=[x for x in run.stderr.splitlines() if x.startswith("PROCESS ")]
                            if len(proc)!=1:
                                raise ValueError("missing process metrics")
                            row["process_metrics"]={k:float(v) for k,v in (x.split("=") for x in proc[0].split()[1:])}
                            row["status"]="ok"
                    except subprocess.TimeoutExpired as e:
                        row.update(status="timeout",stdout=str(e.stdout),stderr=str(e.stderr))
                    except Exception as e:
                        row.update(status="failed",error=str(e))
                    row["process_wall_ns"]=time.monotonic_ns()-start
                    rows.append(row)
                    log.write(json.dumps(row)+"\n")
                    log.flush()
                    print("L4 trial",args.kind,regime,policy,cap,trial,row["status"],row.get("elapsed_ns"),flush=True)
    summary=[]
    complete=True
    for regime in REGIMES:
        groups={}
        digests={x["digest"] for x in rows if x["regime"]==regime and x["status"]=="ok"}
        complete &= len(digests)==1
        for policy,cap in CONFIGS:
            group=[x for x in rows if x["regime"]==regime and x["policy"]==policy and x["cap"]==cap]
            measured=[x for x in group if x["trial"]>=0 and x["status"]=="ok"]
            warmup=any(x["trial"]==-1 and x["status"]=="ok" for x in group)
            item=dict(regime=regime,policy=policy,cap=cap,completed=len(measured),warmup_ok=warmup)
            complete &= len(measured)==3 and warmup
            if measured:
                t=[x["elapsed_ns"] for x in measured]
                item.update(median_ns=statistics.median(t),q1_ns=quantile(t,.25),q3_ns=quantile(t,.75),
                            min_ns=min(t),max_ns=max(t),median_reused=statistics.median(x["reused"] for x in measured),
                            median_rss_kib=statistics.median(x["process_metrics"]["rss_kib"] for x in measured),
                            median_history_bytes=statistics.median(x["history_peak_bytes"] for x in measured))
            groups[(policy,cap)]=item
        for (policy,cap),item in groups.items():
            baseline=groups[("off",cap)]
            if item["completed"]==baseline["completed"]==3 and len(digests)==1:
                item["speedup_vs_matched_off"]=baseline["median_ns"]/item["median_ns"]
            summary.append(item)
    result=dict(kind=args.kind,complete=bool(complete),secondary=True,results=summary)
    (out/"summary.json").write_text(json.dumps(result,indent=2)+"\n")
    print("L4_SUMMARY",json.dumps(result),flush=True)
    return 0 if complete else 1


if __name__=="__main__":
    raise SystemExit(main())
