#!/usr/bin/env python3
"""Exact row maxima for the numerical marked-path relaxation."""
from math import comb
from random import Random


def smawk(rows, cols, value):
    """Find leftmost row maxima of a totally monotone matrix."""
    maxima = {}

    def solve(rr, cc):
        if not rr:
            return
        reduced = []
        for col in cc:
            while reduced and value(rr[len(reduced) - 1], col) > value(rr[len(reduced) - 1], reduced[-1]):
                reduced.pop()
            if len(reduced) < len(rr):
                reduced.append(col)
        solve(rr[1::2], reduced)
        position = {col: i for i, col in enumerate(reduced)}
        lo = 0
        for j in range(0, len(rr), 2):
            hi = position[maxima[rr[j + 1]]] if j + 1 < len(rr) else len(reduced) - 1
            best = reduced[lo]
            score = value(rr[j], best)
            for k in range(lo + 1, hi + 1):
                col = reduced[k]
                z = value(rr[j], col)
                if z > score:
                    best, score = col, z
            maxima[rr[j]] = best
            lo = hi

    solve(rows, cols)
    return [maxima[row] for row in rows]


def transfer(s):
    """Return values, greatest-u maximizers, and exact integer oracle calls."""
    if not s or min(s) < 0:
        raise ValueError("expected a nonempty nonnegative vector")
    d = len(s) - 1
    calls = 0
    source = [u for u in range(d, -1, -1) if s[u]]
    if not source:
        return [0] * (d + 1), [d] * (d + 1), 0

    def val(v, u):
        nonlocal calls
        calls += 1
        return s[u] * comb(d + u - v, u)

    arg = smawk(list(range(d + 1)), source, val)
    scores = [val(v, u) for v, u in enumerate(arg)]
    return scores, arg, calls


def replay():
    rng = Random(318)
    checks = max_ratio = 0
    for d in range(81):
        seq = [[0] * (d + 1), [1] * (d + 1), list(range(d + 1))]
        seq += [[rng.choice([0, 1, 2, rng.getrandbits(248)]) for _ in range(d + 1)] for _ in range(50)]
        for s in seq:
            got, arg, calls = transfer(s)
            want = [max((s[u] * comb(d + u - v, u), u) for u in range(d + 1)) for v in range(d + 1)]
            assert list(zip(got, arg)) == want
            checks += 1
            max_ratio = max(max_ratio, calls / (d + 1))
    for d in (128, 256, 512, 1024, 2048):
        s = [0] * d + [1]
        total = 0
        for _ in range(4):
            s, _, calls = transfer(s)
            total += calls
        print(f"D={d}: calls={total}, dense calls={4 * (d+1)**2}, terminal value bits={s[0].bit_length()}")
    print(f"PASS {checks} dense comparisons; max sampled calls/(D+1)={max_ratio:.3f}")


if __name__ == "__main__":
    replay()
