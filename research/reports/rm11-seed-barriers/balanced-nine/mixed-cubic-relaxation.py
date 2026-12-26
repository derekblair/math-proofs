"""Exact Parseval and mixed cubic congruence pre-screen.
Run from the continuation workspace. Correlations between coordinates
and the signed cross moment are deliberately relaxed.
"""
from collections import Counter
from pathlib import Path

M = 768
MASK = (1 << M) - 1

def rotate(v, n):
    return ((v << n) | (v >> (M - n))) & MASK

def check(a, k):
    opts = []
    for x in a:
        ts = [t for t in range(-k, k + 1, 2)
              if (x+t-2) % 4 == 0 and abs(x-3*t) in (2, 6, 10, 18)]
        opts.append(sorted({(t*t, (x*(t**3 - (3*k-2)*t)) % M) for t in ts}))
    if any(not o for o in opts):
        return False
    opts.sort(key=len)
    goal = 128*k
    mins, maxs = [0]*(len(a)+1), [0]*(len(a)+1)
    for i in range(len(a)-1, -1, -1):
        mins[i] = mins[i+1] + opts[i][0][0]
        maxs[i] = maxs[i+1] + opts[i][-1][0]
    states = {0: 1}
    for i, o in enumerate(opts):
        nxt = {}
        lo, hi = goal-maxs[i+1], goal-mins[i+1]
        for old, v in states.items():
            for e, d in o:
                if lo <= (r := old+e) <= hi:
                    nxt[r] = nxt.get(r, 0) | rotate(v, d)
        states = nxt
        if not states:
            return False
    return bool(states.get(goal, 0) & 1)

if __name__ == "__main__":
    stats = Counter()
    for row in Path("k10-12/local.jobs").read_text().splitlines():
        j, k, w = map(int, row.split())
        raw = Path(f"k10-12/rep-11-7-{j}.base").read_text().split()
        a = list(map(int, raw[129:257]))
        assert len(a) == 128 and sum(x % 3 != 0 for x in a) == 11
        keep = check(a, k)
        stats[k, keep] += 1
        if not keep:
            print("rejected", j, k, w, flush=True)
    print(sorted(stats.items()))

    from itertools import combinations
    from random import Random
    rng = Random(1342)
    for n in range(256):
        k = (10, 11, 12)[n % 3]
        supp = rng.sample(range(128), k)
        c = {x: rng.choice((-1, 1)) for x in supp}
        f = [rng.choice((-1, 0, 1)) for x in range(128)]
        T, A = [], []
        for y in range(128):
            chars = [(-1 if (x & y).bit_count() % 2 else 1) for x in range(128)]
            T.append(sum(c[x]*chars[x] for x in supp))
            A.append(sum(f[x]*chars[x] for x in range(128)))
        triple = sum(c[a]*c[b]*c[d]*f[a ^ b ^ d] for a,b,d in combinations(supp, 3))
        lhs = sum(x*(t**3-(3*k-2)*t) for x,t in zip(A,T))
        assert lhs == 768*triple
    print("256 independently expanded Walsh / signed triple checks passed")
