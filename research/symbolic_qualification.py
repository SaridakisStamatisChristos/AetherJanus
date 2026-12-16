"""Independent solver checks every assignment in bounded adversarial fixtures."""
import itertools
import json
import pathlib
import sys
import tempfile

import z3

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "python"))
from janus_symbolic import invoke, solve


def value(ty, n):
    return {ty: bool(n) if ty == "bool" else str(n)}


def domain(target, ty, values, step=0):
    return dict(step=step, target=target, choices=["NoChange"] + [
        {"Set": {"value": value(ty, n), "cost": 1 + j % 3}} for j, n in enumerate(values)])


def problem(types, ops, domains=(), allowed=("Halted",), goal=None, fuel=8, tape=(), channels=()):
    return dict(program=dict(format="janus-program-v1", registers=types,
                heap={"type": "i64", "capacity": 4, "default": {"i64": "0"}},
                channels=list(channels), instructions=ops),
                fuel=fuel, tape=list(tape),
                manifest=dict(prefix=[], domains=list(domains), allowed=list(allowed), goal=goal or [{"Bool": True}]))


def cell(r, ty, x, cmp="Eq"):
    return {"Cell": {"location": {"Register": r}, "cmp": cmp, "value": value(ty, x)}}


def fixtures():
    faults = [{"Fault": f} for f in ("Overflow","DivideByZero","InvalidShift","Address","TapeExhausted","TapeMismatch")]
    for ty, vals in [("i64", [-9223372036854775808, -1, 1, 2, 9223372036854775807]),
                     ("u64", [1, 2, 63, 64, 18446744073709551615])]:
        for op in ("ADD","SUB","MUL","DIV","REM","AND","OR","XOR","EQ","NE","LT","LE","GT","GE"):
            dst = 3 if op in ("EQ","NE","LT","LE","GT","GE") else 2
            ops=[dict(op=op,dst=dst,lhs=0,rhs=1),dict(op="HALT")]
            ds=[domain({"Register":0},ty,vals),domain({"Register":1},ty,vals)]
            # Every case is checked for successful or faulted outcome AND selected cell observations.
            yield problem([ty,ty,ty,"bool"],ops,ds)
            yield problem([ty,ty,ty,"bool"],ops,ds,allowed=faults[:2])
            yield problem([ty,ty,ty,"bool"],ops,ds,goal=[cell(dst,"bool" if dst==3 else ty,1)])
        for op in ("SHL","SHR"):
            yield problem([ty,"u64",ty],[dict(op=op,dst=2,value=0,count=1),dict(op="HALT")],
                          [domain({"Register":0},ty,vals),domain({"Register":1},"u64",[1,63,64,65])],
                          allowed=["Halted",faults[2]],goal=[cell(2,ty,0)])
    for op in ("NEG","NOT","MOV"):
        yield problem(["i64","i64"],[dict(op=op,dst=1,src=0),dict(op="HALT")],
                      [domain({"Register":0},"i64",[-9223372036854775808,-1,1,7])],
                      allowed=["Halted",faults[0]],goal=[cell(1,"i64",0,"Ge")])
    ops=[dict(op="BR",cond=0,yes=1,no=3),dict(op="CONST",dst=1,value={"i64":"7"}),
         dict(op="JMP",target=4),dict(op="CONST",dst=1,value={"i64":"9"}),dict(op="HALT")]
    for fuel in (1,2,3,4,5):
        yield problem(["bool","i64"],ops,[domain({"Register":0},"bool",[True]),
                      domain({"Register":1},"i64",[11],step=3)],allowed=["Halted","FuelExhausted"],fuel=fuel,
                      goal=[cell(1,"i64",7),cell(1,"i64",9),"Or"])
    ops=[dict(op="STORE",index=0,src=1),dict(op="LOAD",dst=2,index=0),dict(op="HALT")]
    yield problem(["u64","i64","i64"],ops,[domain({"Register":0},"u64",[1,3,4,2**64-1]),
                domain({"Register":1},"i64",[-3,7]),domain({"Heap":1},"i64",[9],step=1)],
                allowed=["Halted",faults[3]],goal=[cell(2,"i64",9)])
    ops=[dict(op="READ",dst=0,channel=0),dict(op="EMIT",channel=0,src=0),dict(op="HALT")]
    for tape in ([],[{"channel":0,"value":{"i64":"7"}}],[{"channel":1,"value":{"i64":"7"}}],
                 [{"channel":0,"value":{"bool":True}}]):
        yield problem(["i64"],ops,[],allowed=["Halted",faults[4],faults[5]],tape=tape,
                     channels=[{"name":"x","type":"i64"},{"name":"y","type":"i64"}],
                     goal=[{"Output":{"index":0,"item":{"channel":0,"value":{"i64":"7"}}}}])
    yield problem(["bool","i64","i64","i64"],[dict(op="SELECT",dst=3,cond=0,yes=1,no=2),
                  dict(op="ASSERT",cond=0),dict(op="HALT")],
                  [domain({"Register":0},"bool",[True]),domain({"Register":1},"i64",[7]),domain({"Register":2},"i64",[9])],
                  allowed=["Halted","AssertFailed"],goal=[cell(3,"i64",7)])


STATUS = ["Running","Halted","AssertFailed","FuelExhausted", *[
    {"Fault": f} for f in ("Overflow","DivideByZero","InvalidShift","Address","TapeExhausted","TapeMismatch")
]]


def decode_bv(v, ty):
    if ty == "bool":
        assert v in (0, 1)
        return value(ty, v)
    if ty == "i64" and v >= 2**63:
        v -= 2**64
    return value(ty, v)


def check_projection(model, exported, p, ref):
    t = exported["root_fuel"]
    root_step = exported["root_step"]
    pg = p["program"]
    state = ref["state"]
    evaluate = lambda expr: model.eval(expr, model_completion=True)
    number = lambda expr: evaluate(expr).as_long()
    integer = lambda key: number(z3.Int(f"{key}{t}"))
    assert z3.is_true(evaluate(z3.Bool("eligible"))) == ref["eligible"]
    assert z3.is_true(evaluate(z3.Bool("accepted"))) == ref["accepted"]
    assert STATUS[integer("st")] == state["status"]
    assert integer("pc") == state["pc"]
    assert root_step + integer("n") == state["step"]
    assert t - integer("n") == state["fuel"]
    assert number(z3.BitVec(f"cur{t}", 64)) == state["cursor"]
    for i, ty in enumerate(pg["registers"]):
        assert decode_bv(number(z3.BitVec(f"r{t}_{i}", 64)), ty) == state["registers"][i]
    heap = z3.Array(f"h{t}", z3.BitVecSort(64), z3.BitVecSort(64))
    for i in range(pg["heap"]["capacity"]):
        actual = decode_bv(number(z3.Select(heap, z3.BitVecVal(i, 64))), pg["heap"]["type"])
        assert actual == state["heap"].get(str(i), pg["heap"]["default"])
    out = z3.Array(f"o{t}", z3.IntSort(), z3.BitVecSort(64))
    ch = z3.Array(f"ch{t}", z3.IntSort(), z3.IntSort())
    assert integer("len") == len(state["output"])
    for i, item in enumerate(state["output"]):
        channel = number(z3.Select(ch, i))
        assert channel == item["channel"]
        assert decode_bv(number(z3.Select(out, i)), pg["channels"][channel]["type"]) == item["value"]


def main():
    binary=sys.argv[1]
    cases=0
    programs=0
    with tempfile.TemporaryDirectory() as tmp:
        path=pathlib.Path(tmp)/"problem.json"
        choices_path=pathlib.Path(tmp)/"choices.json"
        for p in fixtures():
            path.write_text(json.dumps(p),encoding="utf-8")
            exported=invoke(binary,"symbolic-export",path)
            solver=z3.Solver()
            solver.set(timeout=10000)
            solver.from_string(exported["smtlib"])
            execution = invoke(binary, "symbolic-execution", path)
            full = z3.Solver()
            full.set(timeout=10000)
            full.from_string(execution["smtlib"])
            ds=p["manifest"]["domains"]
            assert exported["domains"]==len(ds)
            for choices in itertools.product(*(range(len(d["choices"])) for d in ds)):
                solver.push()
                solver.add(*(z3.Int(f"c{i}")==x for i,x in enumerate(choices)))
                result=solver.check()
                choices_path.write_text(json.dumps(choices),encoding="utf-8")
                ref=invoke(binary,"symbolic-check",path,"--choices",choices_path)
                assert result in (z3.sat,z3.unsat),(programs,choices,result)
                assert (result==z3.sat)==(ref["verdict"]=="FeasibleNotProven"),(programs,choices,result,ref,p)
                solver.pop()
                full.push()
                full.add(*(z3.Int(f"c{i}")==x for i,x in enumerate(choices)))
                assert full.check()==z3.sat,(programs,choices,"transition not total")
                snapshot=invoke(binary,"symbolic-state",path,"--choices",choices_path)
                check_projection(full.model(), execution, p, snapshot)
                assert snapshot["accepted"]==(ref["verdict"]=="FeasibleNotProven")
                full.pop()
                cases+=1
            programs+=1
        proof=pathlib.Path(tmp)/"witness.jcert"
        example=pathlib.Path("examples/assertion-problem.json")
        result=solve(binary,example,10000,proof)
        assert result["verdict"]=="FeasibleNotProven" and result["rank"]=="2" and result["cost"]=="1",result
        assert not result["solver_optimality_certified"]
        invoke(binary,"verify",example,proof)
        impossible=problem(["bool"],[dict(op="ASSERT",cond=0),dict(op="HALT")])
        path.write_text(json.dumps(impossible),encoding="utf-8")
        assert solve(binary,path)["verdict"]=="Unknown"
        # Wrong model must be rejected, not promoted or certified.
        choices_path.write_text("[0]",encoding="utf-8")
        assert invoke(binary,"symbolic-check",example,"--choices",choices_path)["verdict"]=="Unknown"
    print(f"K4 solver={z3.get_version_string()} fixtures={programs} exhaustive_assignments={cases} mismatches=0 terminal_state_comparisons={cases} witness_certificate=verified unchecked_unsat=Unknown")


if __name__=="__main__":
    main()
