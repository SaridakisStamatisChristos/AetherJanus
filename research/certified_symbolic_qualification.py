"""End-to-end proof gate: independently verified RUP certificates, not solver verdicts."""
import copy
import itertools
import json
import pathlib
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/"python"))
from janus_symbolic import invoke
from symbolic_qualification import problem,domain,cell


def run(binary,p,args,expected):
    out=invoke(binary,*args)
    assert out["verdict"]==expected,(out,p,args)
    return out


def frames(raw):
    magic=b"janus:certificate:v1\0"
    assert raw.startswith(magic)
    at=len(magic)
    rows=[]
    while at<len(raw):
        n=struct.unpack_from(">I",raw,at)[0]
        at+=4
        rows.append(raw[at:at+n])
        at+=n
    assert at==len(raw)
    return magic,rows


def assemble(magic,rows):
    return magic+b"".join(struct.pack(">I",len(x))+x for x in rows)


def main():
    binary=sys.argv[1]
    verifier=sys.argv[2]
    checked=0
    with tempfile.TemporaryDirectory() as tmp:
        d=pathlib.Path(tmp)
        f=d/"p.json"
        c=d/"choices.json"
        proof=d/"proof.jcert"
        # Exponential domain, contradiction independent of every choice.
        n=40
        ds=[domain({"Register":i},"bool",[True]) for i in range(n)]
        p=problem(["bool"]*(n+1),[dict(op="XOR",dst=n,lhs=0,rhs=0),
            dict(op="ASSERT",cond=n),dict(op="HALT")],ds,fuel=3)
        f.write_text(json.dumps(p))
        out=run(binary,p,["symbolic-prove",f,"--certificate",proof],"Infeasible")
        assert int(out["cardinality"])==2**40 and out["guest_steps"]==0 and out["proof_bytes"]<100000,out
        subprocess.run([verifier,str(proof)],check=True,capture_output=True)
        raw=proof.read_bytes()
        magic,rows=frames(raw)
        record=json.loads(rows[6])
        assert "SymbolicUnsat" in record["leaf"]
        # Remove the final contradiction, corrupt literal range, and mutate a bound.
        for mode in range(3):
            bad=copy.deepcopy(record)
            if mode==0: bad["leaf"]["SymbolicUnsat"]["additions"]=[]
            elif mode==1: bad["leaf"]["SymbolicUnsat"]["additions"]=[[2147483647],[]]
            else: bad["bound"]["rank"]=1
            changed=rows.copy()
            changed[6]=json.dumps(bad,separators=(",",":")).encode()
            invalid=d/f"invalid{mode}.jcert"
            invalid.write_bytes(assemble(magic,changed))
            assert subprocess.run([verifier,str(invalid)],capture_output=True).returncode!=0
        proof.unlink()
        checked+=1
        # A non-unit-propagation contradiction exercises learned clauses.
        # (x or y) and (x or not y) and (not x or y) and (not x or not y)
        p=problem(["bool","bool"],[dict(op="HALT")],
            [domain({"Register":0},"bool",[True]),domain({"Register":1},"bool",[True])],
            goal=[cell(0,"bool",1),cell(1,"bool",1),"Or",
                  cell(0,"bool",1),cell(1,"bool",0),"Or","And",
                  cell(0,"bool",0),cell(1,"bool",1),"Or","And",
                  cell(0,"bool",0),cell(1,"bool",0),"Or","And"],fuel=1)
        f.write_text(json.dumps(p))
        run(binary,p,["symbolic-prove",f,"--certificate",proof],"Infeasible")
        subprocess.run([verifier,str(proof)],check=True,capture_output=True)
        proof.unlink()
        checked+=1
        # Canonical cost/rank optimum: OR of two selectable flags. With equal
        # costs, rank 1 (0,1) beats rank 2 (1,0).
        p=problem(["bool","bool","bool"],[dict(op="OR",dst=2,lhs=0,rhs=1),
            dict(op="ASSERT",cond=2),dict(op="HALT")],
            [domain({"Register":0},"bool",[True]),domain({"Register":1},"bool",[True])],fuel=3)
        f.write_text(json.dumps(p))
        c.write_text("[0,1]")
        run(binary,p,["symbolic-prove",f,"--choices",c,"--certificate",proof],"Optimal")
        subprocess.run([verifier,str(proof)],check=True,capture_output=True)
        proof.unlink()
        c.write_text("[1,0]")
        run(binary,p,["symbolic-prove",f,"--choices",c,"--certificate",proof],"Unknown")
        assert not proof.exists()
        run(binary,p,["symbolic-prove",f,"--certificate",proof],"Unknown")
        assert not proof.exists()
        checked+=1
        # Verify branch, late edit, stop time, fuel and status predicates against
        # exhaustive reference search on every two-domain variant.
        ops=[dict(op="BR",cond=0,yes=1,no=2),dict(op="HALT"),dict(op="NOT",dst=1,src=1),dict(op="HALT")]
        for fuel,late,expect in itertools.product(range(1,5),range(0,5),(False,True)):
            p=problem(["bool","bool"],ops,[domain({"Register":0},"bool",[True]),
              domain({"Register":1},"bool",[True],step=late)],fuel=fuel,
              allowed=["Halted","FuelExhausted"],goal=[cell(1,"bool",expect)])
            f.write_text(json.dumps(p))
            feasible=[]
            for choices in itertools.product(range(2),repeat=2):
                c.write_text(json.dumps(choices))
                v=invoke(binary,"symbolic-check",f,"--choices",c)
                if v["verdict"]=="FeasibleNotProven":
                    feasible.append((int(v["cost"]),int(v["rank"]),choices))
            args=["symbolic-prove",f,"--certificate",proof]
            if feasible:
                c.write_text(json.dumps(min(feasible)[2]))
                args.extend(["--choices",c])
            run(binary,p,args,"Optimal" if feasible else "Infeasible")
            subprocess.run([verifier,str(proof)],check=True,capture_output=True)
            proof.unlink()
            checked+=1
        # Exact-number v2 remains outside the fixed-width bit-blast.
        p=problem(["bigint"],[dict(op="HALT")],fuel=1)
        p["program"]["format"]="janus-program-v2"
        f.write_text(json.dumps(p))
        run(binary,p,["symbolic-prove",f,"--certificate",proof],"Unknown")
        assert not proof.exists()
    print(f"CHECKED_RUP certificates={checked} large_cardinality={2**40} mutation_rejections=3 unsupported=Unknown nonoptimal=Unknown")


if __name__=="__main__":
    main()
