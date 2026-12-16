"""Independent SAT solver differential check of the trusted CNF reconstruction."""
import itertools
import json
import pathlib
import subprocess
import sys
import tempfile
import z3

sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/"python"))
from janus_symbolic import invoke
from symbolic_qualification import fixtures, problem, domain, cell


def main():
    binary=sys.argv[1]
    verifier=sys.argv[2]
    cases=0
    count=0
    limited=0
    proved=0
    with tempfile.TemporaryDirectory() as tmp:
        d=pathlib.Path(tmp)
        f=d/"p.json"
        c=d/"choices.json"
        proof=d/"proof.jcert"
        for p in fixtures():
            f.write_text(json.dumps(p),encoding="utf-8")
            raw=subprocess.run([binary,"symbolic-cnf",str(f)],capture_output=True,text=True,timeout=60)
            if raw.returncode:
                # A declared CNF construction cap is a nonqualified case, not a match.
                if "Limit" not in raw.stderr:
                    raise RuntimeError(raw.stderr)
                limited+=1
                print("BITBLAST_LIMIT",count,p["program"]["instructions"],flush=True)
                count+=1
                continue
            result=json.loads(raw.stdout)
            vs=[None]+[z3.Bool(f"b{i}") for i in range(1,result["variables"]+1)]
            def lit(x):
                return vs[x] if x>0 else z3.Not(vs[-x])
            solver=z3.Solver()
            solver.set(timeout=10000)
            solver.add(*(z3.Or(*(lit(x) for x in clause)) for clause in result["clauses"]))
            ds=p["manifest"]["domains"]
            assert len(result["choices"])==len(ds)
            best=[]
            for choices in itertools.product(*(range(len(d["choices"])) for d in ds)):
                actual=solver.check(*(vs[row[i]] for row,i in zip(result["choices"],choices)))
                c.write_text(json.dumps(choices),encoding="utf-8")
                ref=invoke(binary,"symbolic-check",f,"--choices",c)
                assert actual in (z3.sat,z3.unsat),(count,choices,actual)
                assert (actual==z3.sat)==(ref["verdict"]=="FeasibleNotProven"),(count,choices,actual,ref,p)
                if actual==z3.sat:
                    best.append((int(ref["cost"]),int(ref["rank"]),choices))
                cases+=1
            count+=1
            if count%10==0:print("BITBLAST_PROGRESS",count,cases,limited,flush=True)
        # Portable proof examples for arithmetic overflow, memory, tape/output.
        samples=[
            problem(["u64","u64","u64"],[dict(op="ADD",dst=2,lhs=0,rhs=1),dict(op="HALT")],
                    [domain({"Register":0},"u64",[1,2**64-1]),domain({"Register":1},"u64",[1])],
                    goal=[cell(2,"u64",1)],fuel=2),
            problem(["i64","i64","i64"],[dict(op="DIV",dst=2,lhs=0,rhs=1),dict(op="HALT")],
                    [domain({"Register":0},"i64",[-1,7]),domain({"Register":1},"i64",[1,2])],
                    goal=[cell(2,"i64",3)],fuel=2),
            problem(["u64","i64","i64"],[dict(op="STORE",index=0,src=1),dict(op="LOAD",dst=2,index=0),dict(op="HALT")],
                    [domain({"Register":0},"u64",[1,4]),domain({"Register":1},"i64",[7])],
                    goal=[cell(2,"i64",7)],fuel=3),
            problem(["i64"],[dict(op="READ",dst=0,channel=0),dict(op="EMIT",channel=0,src=0),dict(op="HALT")],
                    [],fuel=3,tape=[{"channel":0,"value":{"i64":"7"}}],channels=[{"name":"x","type":"i64"}],
                    goal=[{"Output":{"index":0,"item":{"channel":0,"value":{"i64":"8"}}}}]),
        ]
        for p in samples:
            f.write_text(json.dumps(p),encoding="utf-8")
            best=[]
            for choices in itertools.product(*(range(len(x["choices"])) for x in p["manifest"]["domains"])):
                c.write_text(json.dumps(choices),encoding="utf-8")
                ref=invoke(binary,"symbolic-check",f,"--choices",c)
                if ref["verdict"]=="FeasibleNotProven":best.append((int(ref["cost"]),int(ref["rank"]),choices))
            args=["symbolic-prove",f,"--certificate",proof]
            if best:
                c.write_text(json.dumps(min(best)[2]),encoding="utf-8")
                args.extend(["--choices",c])
            out=invoke(binary,*args,timeout=60)
            assert out["verdict"]==("Optimal" if best else "Infeasible"),(out,p)
            subprocess.run([verifier,str(proof)],check=True,capture_output=True)
            proof.unlink()
            proved+=1
    print(f"BITBLAST fixtures={count} limited={limited} assignments={cases} mismatches=0 independently_verified_certificates={proved}")


if __name__=="__main__":
    main()
