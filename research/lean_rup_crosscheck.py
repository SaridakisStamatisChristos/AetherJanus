"""Generate untrusted unit hints for an actual Rust RUP proof, check in Lean."""
import copy
import json
import pathlib
import subprocess
import sys
import tempfile

sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/"python"))
from janus_symbolic import invoke
from certified_symbolic_qualification import frames
from symbolic_qualification import problem,domain,cell


def hints(db,clause):
    known=set(-x for x in clause)
    units=[]
    while True:
        changed=False
        for row in db:
            if any(x in known for x in row):
                continue
            free=[x for x in row if -x not in known]
            if not free:
                return dict(clause=clause,units=units,conflictClause=row)
            if len(free)==1:
                lit=free[0]
                known.add(lit)
                units.append(dict(clause=row,literal=lit))
                changed=True
        if not changed:
            raise AssertionError("not a RUP addition")


def main():
    binary=sys.argv[1]
    verifier=sys.argv[2]
    with tempfile.TemporaryDirectory() as tmp:
        d=pathlib.Path(tmp)
        f=d/"problem.json"
        cert=d/"proof.jcert"
        wire=d/"proof.json"
        p=problem(["bool","bool"],[dict(op="HALT")],
            [domain({"Register":0},"bool",[True]),domain({"Register":1},"bool",[True])],
            goal=[cell(0,"bool",1),cell(1,"bool",1),"Or",
                  cell(0,"bool",1),cell(1,"bool",0),"Or","And",
                  cell(0,"bool",0),cell(1,"bool",1),"Or","And",
                  cell(0,"bool",0),cell(1,"bool",0),"Or","And"],fuel=1)
        f.write_text(json.dumps(p),encoding="utf-8")
        out=invoke(binary,"symbolic-prove",f,"--certificate",cert)
        assert out["verdict"]=="Infeasible",out
        subprocess.run([verifier,str(cert)],check=True,capture_output=True)
        formula=invoke(binary,"symbolic-cnf",f)["clauses"]
        _,rows=frames(cert.read_bytes())
        additions=json.loads(rows[6])["leaf"]["SymbolicUnsat"]["additions"]
        db=formula.copy()
        proof=[]
        for clause in additions:
            proof.append(hints(db,clause))
            db.append(clause)
        data=dict(formula=formula,proof=proof)
        wire.write_text(json.dumps(data),encoding="utf-8")
        verified=subprocess.run(["lean","--run","formal/Rup.lean",str(wire)],check=True,capture_output=True,text=True)
        assert "LEAN_RUP_VERIFIED" in verified.stdout,verified.stdout
        # Tamper with the formula or the final conflict.
        bad=copy.deepcopy(data)
        bad["proof"][-1]["conflictClause"]=[999999]
        wire.write_text(json.dumps(bad),encoding="utf-8")
        rejected=subprocess.run(["lean","--run","formal/Rup.lean",str(wire)],capture_output=True,text=True)
        assert rejected.returncode==1 and "LEAN_RUP_REJECTED" in rejected.stderr,(rejected.returncode,rejected.stderr)
        print(f"LEAN_RUST_CROSSCHECK clauses={len(formula)} additions={len(proof)} valid=accepted mutated=rejected")


if __name__=="__main__":
    main()
