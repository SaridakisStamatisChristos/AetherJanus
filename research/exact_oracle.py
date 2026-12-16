"""Independent seeded scalar oracle, not a VM integration test."""
import fractions
import json
import random
import subprocess
import sys

rng = random.Random(20261216)
inputs = []
expected = []


def add(args, value):
    inputs.append(json.dumps(args, separators=(",", ":")))
    expected.append(value)


for width in (1, 8, 64, 128, 256, 1024, 4096):
    for _ in range(32):
        a, b = [rng.getrandbits(width) * rng.choice((-1, 1)) for _ in range(2)]
        q = abs(a) // abs(b) * (-1 if (a < 0) != (b < 0) else 1) if b else 0
        for op, value in (("add", a+b), ("sub", a-b), ("mul", a*b),
                          ("div", q), ("rem", a-q*b)):
            add([op, str(a), str(b)], {"error": "DivideByZero"} if not b and op in ("div", "rem") else {"bigint": str(value)})
        x = fractions.Fraction(a, rng.getrandbits(width) + 1)
        y = fractions.Fraction(b, rng.getrandbits(width) + 1)
        for op, value in (("add", x+y), ("sub", x-y), ("mul", x*y),
                          ("div", x/y if y else None)):
            result = {"error": "DivideByZero"} if value is None else {
                "rational": {"numerator": str(value.numerator), "denominator": str(value.denominator)}
            }
            add([op, str(x.numerator), str(x.denominator), str(y.numerator), str(y.denominator)], result)

result = subprocess.run([sys.argv[1]], input="\n".join(inputs)+"\n", text=True,
                        capture_output=True, check=True, timeout=180)
actual = [json.loads(line) for line in result.stdout.splitlines()]
assert len(actual) == len(expected), (len(actual), len(expected))
for i, (a, b) in enumerate(zip(actual, expected)):
    assert a == b, (inputs[i], a, b)
print(f"K1/K2 scalar oracle cases={len(expected)} widths=1,8,64,128,256,1024,4096 mismatches=0")
