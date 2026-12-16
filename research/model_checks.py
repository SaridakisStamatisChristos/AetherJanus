"""Small executable model checks. Not a refinement proof of Rust."""
from itertools import product

# Three Boolean cells, two possible dynamic addresses, straight-line programs.
# (opcode, destination, operand), with COPY and XOR reading the pre-state.
ops = [(kind, d, x) for kind in ("const", "copy", "xor", "load")
       for d in range(3) for x in range(2 if kind == "const" else 3)]
states = list(product((0, 1), repeat=3))


def run(program, initial):
    state = list(initial)
    footprint, writes = {}, {}
    for kind, d, x in program:
        def read(i):
            v = state[i]
            if i not in writes:
                footprint.setdefault(i, v)
            return v
        if kind == "const":
            value = x
        elif kind == "copy":
            value = read(x)
        elif kind == "xor":
            value = read(d) ^ read(x)
        else:
            value = read(read(x))
        state[d] = value
        writes[d] = value
    return tuple(state), footprint, writes


def footprint_check():
    programs = hits = 0
    for program in product(ops, repeat=3):
        programs += 1
        for source in states:
            _, footprint, writes = run(program, source)
            for target in states:
                if all(target[k] == v for k, v in footprint.items()):
                    hits += 1
                    patched = list(target)
                    for k, v in writes.items():
                        patched[k] = v
                    assert tuple(patched) == run(program, target)[0], (program, source, target)
    return programs, hits


def partitions(radices):
    """Enumerate all prefix-tree cuts, including the root cut."""
    if not radices:
        return [[()]]
    child = partitions(radices[1:])
    cuts = [[()]]
    for children in product(child, repeat=radices[0]):
        cuts.append([(i,) + prefix for i, cut in enumerate(children) for prefix in cut])
    return cuts


def interval(prefix, radices):
    first = 0
    for i, radix in enumerate(radices):
        first = first * radix + (prefix[i] if i < len(prefix) else 0)
    count = 1
    for radix in radices[len(prefix):]:
        count *= radix
    return first, count


def partition_check():
    cases = 0
    for radices in ((2, 2, 2), (2, 3), (3, 2, 2), (1, 2, 1, 2)):
        total = interval((), radices)[1]
        for cut in partitions(radices):
            intervals = [interval(prefix, radices) for prefix in cut]
            cursor = 0
            for first, count in intervals:
                assert first == cursor
                cursor += count
            assert cursor == total
            cases += 1
    return cases


if __name__ == "__main__":
    programs, hits = footprint_check()
    cuts = partition_check()
    print(f"K5 bounded_model programs={programs} valid_substitutions={hits} partition_cuts={cuts}")
