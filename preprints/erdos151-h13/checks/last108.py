"""Inventories left by the six-entry rows, conditional on the 77/69 floors.

Use 76 and, separately, 77 as a price on marked restorations of order
26. The latter needs the independent four-mark calculation at 26/76.
Distinguish private sizes, labels, and the position of a spare if any.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from five_load import profiles

MARKS = tuple(1 << a for a in range(6))
PAIRS = [a+b for a,b in combinations(MARKS,2)]


def direct(g, n):
    # A full group precludes a repeated pair, by §35 on its two marks.
    # At most one pair has two short ends. Its multiplicity is at most two.
    short = [1 << a for a,k in enumerate(g) if k < 4]
    pool = PAIRS + ([sum(short)] if len(short) == 2 else [])
    for ds in set(combinations(sorted(pool),n)):
        if all(6 <= k+sum(bool(a & m) for m in ds) <= 8 for a,k in zip(MARKS,g)):
            # Also check the §181 slots for all K independently.
            if all(k+sum(bool(a&m) and m & S == m for m in ds) <= 3+S.bit_count()
                   for S in range(64) for a,k in zip(MARKS,g) if a&S):
                yield ds


def representatives(g, n, spare):
    moves = [[sum(1 << p[i] for i in range(6) if m >> i & 1) for m in range(64)]
             for p in permutations(range(6)) if all(g[i] == g[p[i]] for i in range(6))]
    seen, marked = set(), set()
    choices = (0,*MARKS) if spare else (0,)
    total = 0
    for ds in profiles(g,[2]*n):
        key = tuple(sorted(ds))
        if key in seen:
            continue
        total += 1
        images = [tuple(sorted(f[m] for m in ds)) for f in moves]
        seen.update(images)
        for v in choices:
            if (key,v) in marked:
                continue
            marked.update((image,f[v]) for image,f in zip(images,moves))
            yield ds,v
    assert seen == set(direct(g,n))
    assert len(marked) == len(seen)*len(choices)
    print('unmarked orbits',total,'labelled',len(seen))


def eligible(g,ds,v,t,s,mid):
    lengths = [k+sum(bool(a&m) for m in ds) for a,k in zip(MARKS,g)]
    assert sum(lengths) == s and s + 2*t + sum(g) == 68
    need = {}
    for a,i in zip(MARKS,lengths):
        if i != 6:
            continue
        # §958 keeping only the expense in this row.
        required = -(16+s)
        for b,j in zip(MARKS,lengths):
            if b == a:
                continue
            z = ds.count(a+b)
            gain = {24:3,25:3,26:mid,27:1,28:1}[32-j+z]
            required += 51-s+gain+z-int(bool(v & (a+b)))
        need[a] = required
    if max(need.values(), default=0) > 2:
        return -1
    # Each expense is a unit at some vertex. The low vertices carry
    # either both or neither since their internal degree sum is even.
    spare = 44-s-t
    low = (*ds,v) if spare else ds
    assert len(low) == 10
    high = list(MARKS)
    if t > int(spare and not v):
        high.append(0)
    for pool in (low,high):
        for x,y in combinations_with_replacement(pool,2):
            if all(m <= bool(x&a)+bool(y&a) for a,m in need.items()):
                if t == 2 and mid == 3 and need:
                    assert len(need) == 2 and set(need.values()) == {2}
                    assert x == y == sum(need) and ds.count(x) == 1
                    assert all(k == 4 for k,a in zip(g,MARKS) if a in need)
                return len(need)
    return -2


def run():
    for t,p,s in [(0,24,44),(1,23,43),(1,24,42),(2,22,42)]:
        print('profile', t,p,s)
        stats = {2: Counter(), 3: Counter()}
        for g in combinations_with_replacement(range(5),6):
            if sum(g) != p:
                continue
            for ds,v in representatives(g,34-t-p,44-s-t):
                for f,counts in stats.items():
                    counts[eligible(g,ds,v,t,s,f)] += 1
        print('price orbits single-fail joint-fail survivors by number of six-entry rows')
        for f,counts in stats.items():
            assert set(counts) <= set(range(-2,4))
            print(74+f, sum(counts.values()), *(counts[k] for k in (-1,-2,0,1,2,3)))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    run()
