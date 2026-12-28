"""An independent label enumeration for six triples at 126 edges.

Use masks for the six marks. Keep repetitions of a label as distinct
vertices. No input from Lean or a graph catalogue is needed.
"""
from itertools import combinations, combinations_with_replacement, permutations
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from seven_room import current as before
from triple_partitions import external_pass

MARKS = tuple(1 << i for i in range(6))
PAIRS = tuple(map(sum, combinations(MARKS, 2)))
TRIPLES = tuple(sorted(map(sum, combinations(MARKS, 3))))


def current(e):
    for row in before(e):
        if e != 126 or row != (6, 14, 48):
            yield row


def representatives():
    # One orbit per multiset of six triples, under all 720 mark permutations.
    maps = [{t: sum(b for a, b in zip(MARKS, perm) if a & t) for t in TRIPLES}
            for perm in permutations(MARKS)]
    seen = set()
    for ts in combinations_with_replacement(TRIPLES, 6):
        if ts not in seen:
            seen.update(tuple(sorted(map(f.get, ts))) for f in maps)
            yield ts
    assert len(seen) == 177100


def rows(labels):
    # The private multiplicity at a mark is forced. For every set S
    # containing that mark, all entries contained in S are independent.
    for a in MARKS:
        group = [v for v in labels if a & v]
        private = 8-len(group)
        if not 0 <= private <= 4:
            return False
        for s in range(1, 64):
            if a & s and private+sum(v & s == v for v in group) > 3+s.bit_count():
                return False
    return True


def extensions(ts, ds, mass):
    # Try every subset of the possible triple edges. Relax the remaining
    # edges to individual capacities and upper bounds on common neighbors.
    edges = [(i, j) for i, j in combinations(range(6), 2) if not ts[i] & ts[j]]
    assert 2*len(edges) == mass
    pools = [{j for j, d in enumerate(ds) if not t & d} for t in ts]
    for count in range(3, len(edges)+1):
        for chosen in combinations(edges, count):
            adj = [set() for _ in ts]
            for i, j in chosen:
                adj[i].add(j)
                adj[j].add(i)
            need = [max(0, 5-2*len(n)) for n in adj]
            if any(n > len(p) for n, p in zip(need, pools)):
                continue
            if any(len(adj[i] & adj[j])+max(0, need[i]+need[j]-len(pools[i] | pools[j])) > 2
                   for i, j in combinations(range(6), 2)):
                continue
            # A double can use only disjoint labels. Sum the minimum
            # internal degrees it needs, even allowing triangles here.
            low = [max(0, 4-2*sum(not t & d for t in ts)) for d in ds]
            if sum(low) > 8*count-22:
                continue
            if any(n > sum(not d & e for e in ds) for d, n in zip(ds, low)):
                continue
            yield chosen


def labels():
    orbits = list(representatives())
    kept = tested = capacity = full = tried = left = 0
    for ts in orbits:
        mass = sum(ts.count(63-t) for t in ts)
        if mass < 6:
            continue
        kept += 1
        limits = sorted(((5-2*ts.count(63-t), t) for t in set(ts)), reverse=True)
        for ds in combinations_with_replacement(PAIRS, 8):
            tested += 1
            if any(n > sum(not d & t for d in ds) for n, t in limits if n > 0):
                continue
            capacity += 1
            if not rows(ts+ds):
                continue
            full += 1
            tried += sum(comb(mass//2, n) for n in range(3, mass//2+1))
            left += sum(1 for _ in extensions(ts, ds, mass))
    assert (len(orbits), kept, tested) == (410, 36, 36*comb(22, 8))
    assert (capacity, full, tried, left) == (686396, 1380, 390425, 0)
    print('triple orbits, retained, double lists, capacity, rows, edge sets, survivors',
          len(orbits), kept, tested, capacity, full, tried, left)


def sparse():
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        assert new <= old and old-new == ({(6, 14, 48)} if e == 126 else set())
        assert all(map(external_pass, old-new))
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
    assert source == [400, 387, 304, 197, 91] and sum(source) == 1379
    assert external == [399, 385, 302, 196, 91] and sum(external) == 1373
    tight = sorted((t, p, s) for t, p, s in current(126) if s+t == 54 and s+2*t+p == 74)
    assert tight == [(7, 13, 47), (8, 12, 46)]
    print('remaining tight excess six', tight)
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    labels()
    sparse()
