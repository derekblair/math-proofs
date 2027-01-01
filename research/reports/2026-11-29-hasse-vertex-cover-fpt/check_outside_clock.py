"""Price controller transitions from labels and tuple digits alone.

Compare each trial boundary, interpolation boundary and final distance
with the Flow interpreter. Proper cores use the existing segmented
runner. The adaptive shortcuts execute literally to the first halt.
"""
from dataclasses import dataclass
from itertools import permutations

import check_flow as flow
import check_segments as segments


def query(n, i, j):
    return i*(2*n+3) + 3*(n*i+j) + 4


def ask(n, i, j):
    return 2*(i+j) + 5 + query(n, i, j)


def seek(xs, i):
    return 2*sum(xs[:i]) + 5*i + 2


def nth(xs, i):
    return 2*seek(xs, i) + 2*xs[i] + 3


def bump(xs, i):
    ticks = 2*seek(xs, i) + i + 2
    xs[i] += 1
    return ticks


def cover(n, edges):
    counts = [0]*n
    labels = range(n-1, -1, -1)
    countdown = 3*n+3  # copy, n tests and exit
    ticks = 6*n+5 + countdown
    for i in labels:
        ticks += countdown
        for j in labels:
            ticks += ask(n, i, j)+1
            if (i, j) not in edges:
                continue
            ticks += countdown
            between = 0
            for v in labels:
                ticks += ask(n, i, v)+1
                if (i, v) in edges:
                    hit = (v, j) in edges
                    ticks += ask(n, v, j)+1+hit
                    between += hit
            ticks += between+2
            if between:
                continue
            for x in (i, j):
                ticks += nth(counts, x)+1
                if counts[x]:
                    ticks += counts[x]+1
                    break
            else:
                for x in (i, j):
                    ticks += 2*x+2+bump(counts, x)
    ticks += countdown
    for x in labels:
        ticks += nth(counts, x)+1
        if counts[x]:
            ticks += counts[x]+2+2*x+2
    ticks += sum(counts)+n+1
    return ticks, [v for v in range(n) if counts[v]]


def restore(xs):
    return 2*sum(xs)+4*len(xs)+1


def pairs(n, edges, core, digits):
    ticks, violations = 1+restore(digits), 0
    for i, x in enumerate(digits):
        ticks += 5*x+7+1+restore(digits[:i])+1
        for y in digits[:i]:
            bad = (x == y) + ((core[x], core[y]) in edges)
            lookup = nth(core, x)+nth(core, y)+query(n, core[x], core[y])+1
            ticks += 5*y+3*min(x, y)+lookup+12+bad+1
            violations += bad
    return ticks, violations


def census(n, edges, core, digits):
    h = len(core)
    size = h+(h+1)**2
    counts = [0]*size
    ticks = 2*(2*h+2) + (5*h+h*(2*h+4)+8) + 1 + (3*size+2) + size+1
    ticks += 2*n+2 + n+1 + n+1
    for v in range(n):
        marks = []
        for mode in ("equal", "upper", "lower"):
            previous = 0
            ticks += 1
            scan = reversed(digits) if mode == "upper" else digits
            for pos, d in enumerate(scan, start=1):
                x = core[d]
                if mode == "equal":
                    hit, price = x == v, 3*min(x, v)+3
                else:
                    i, j = (v, x) if mode == "upper" else (x, v)
                    hit, price = (i, j) in edges, ask(n, i, j)
                fetch = 2*d+3+nth(core, d)+d+1
                ticks += 1+fetch+price+1+(x+1)+(2*d+3)+1
                if hit:
                    ticks += previous+2*pos+3
                    previous = pos
            marks.append(previous)
        e, b, low = marks
        ticks += 3*(h+1)+restore(digits)
        if e:
            ticks += e+b+low+4
            index = e-1
        else:
            ticks += b+2*h+low*(2*h+4)+2*low+8
            index = h+b+low*(h+1)
        ticks += bump(counts, index)+1
    return ticks, tuple(counts)


def weight(n, h):
    w, size = n*n+2, h+(h+1)**2
    mul = 2*w*w+7*w+5
    return (3*(n+size)+8*(w-1)+20 + n*(16*w+20+mul) + size*(4*w+8) + 8*w+8)


@dataclass
class Timing:
    core: list
    trials: list
    cuts: list
    last: int

    @property
    def total(self):
        return self.last + sum(t for t, _ in self.cuts)


def timing(n, edges, adaptive=False):
    front, core = cover(n, edges)
    h, s = len(core), sum(core)
    bound = max(h-1, 0)
    prefix = n+1 + (2*n+2) + n*(2*n+3)+n+2 + 2+n+1 + 3*(n*n+2)+2
    setup = (2*s+5*h+1)+(2*s+4*h+1)+(2*h+2)+1+h*(2*bound+4)+h+2
    close = s+h+h*h+bound+h+4
    ticks = prefix+front+setup
    trials, cuts = [], []
    previous = 0
    for j in range(h**h):
        rank = h**h-1-j
        digits = [rank//h**i % h for i in range(h)]
        ticks += 1
        trials.append(ticks)
        scan, bad = pairs(n, edges, core, digits)
        ticks += scan+1
        if not bad:
            cost, counts = census(n, edges, core, digits)
            assert counts == segments.census(n, edges, tuple(core[x] for x in digits))
            ticks += cost
            if adaptive and h in (0, n):
                ticks += 3*(n*n+1)+8 + (3*n+4 if h else 0)
            else:
                if adaptive:
                    ticks += 3*h+5
                cuts.append((ticks-previous, j))
                previous = ticks
            ticks += weight(n, h)+n+h+(h+1)**2+1
        ticks += bad+1
        zeros = next((i for i, x in enumerate(digits) if x), h)
        ticks += zeros*(2*bound+6) + (4 if zeros == h else 3)
    ticks += 1+close + (9*n*n+9*n+27-prefix)
    return Timing(core, trials, cuts, ticks-previous)


def check(n, edges):
    paired, adaptive = segments.controllers()
    a = timing(n, edges, adaptive=True)
    if a.cuts:
        p = timing(n, edges)
        for body, expected in ((paired, p), (adaptive, a)):
            machine = segments.Segments(n, edges)
            _, last, cuts = machine.schedule(body)
            assert expected.core == machine.core
            assert expected.trials == machine.observed["ordered"], (n, edges, expected.trials[:3],
                                                                    machine.observed["ordered"][:3])
            assert expected.cuts == [(t, j) for t, j, _ in cuts], (n, edges, expected.cuts, cuts)
            assert expected.last == last, (n, edges, expected.last, last)
        assert a.total-p.total == len(p.cuts)*(3*len(p.core)+5)
    else:
        count = sum(all(perm.index(x) < perm.index(y) for x, y in edges)
                    for perm in permutations(range(n)))
        for spare in (-1, 0):
            machine = flow.Machine(flow.encode(n, edges), a.total+spare)
            assert machine.framed(adaptive) == (spare == 0), (n, edges, a.total, machine.clock)
            assert machine.clock == machine.fuel
            assert machine.observed["ordered"] == a.trials
            assert machine.observed["unitCoefficient"] and not machine.observed["pairedInterpolation"]
            if spare == 0:
                assert machine.contents() == {".output": flow.digits(count)}
    return a


def small_posets():
    for n in range(4):
        pairs = list(permutations(range(n), 2))
        for mask in range(2**len(pairs)):
            edges = {e for i, e in enumerate(pairs) if mask >> i & 1}
            if all((x, z) in edges for x, y in edges for v, z in edges if v == y):
                yield n, edges


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions for timing checks")
    cases = [*small_posets()]
    assert len(cases) == 24
    cases += [(4, set()), (4, segments.chains(2, 2)), (5, segments.chains(3, 2)),
              (6, segments.chains(3, 3)), (5, {(i, j) for j in range(5) for i in range(j)
                                              if (j+1) % (i+1) == 0})]
    cases += [(n, {(0, 1)}) for n in range(4, 7)]
    results = [check(n, edges) for n, edges in cases]
    shortcuts = sum(not t.cuts for t in results)
    print(f"Matched {len(cases)} posets including all 24 through three labels.")
    print(f"Matched both segmented controllers on {len(cases)-shortcuts} proper cores "
          f"with {sum(len(t.cuts) for t in results)} calls each across the cases.")
    print(f"Matched adaptive halts and one-tick-short failures on {shortcuts} shortcuts.")
    for n in range(3, 7):
        p = timing(n, {(0, 1)})
        (first, index), = p.cuts
        assert p.core == [0, 1] and index == 1
        print(f"One edge on {n} labels, first {first}, last {p.last}, outside {p.total}/{p.total+11}.")
    print("Python checks only. No proper-core interpolation through halt or Lean execution.")
