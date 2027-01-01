"""Regenerate the six core catalogues by averaged cuts at every level.

Only the canonical relabeling is reused from the original core generator.
Compare the full sorted lists with tight_catalogue, including the empty ones.
"""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from floor_extensions import canonical
from tight_catalogue import catalogue, SLOPES

ALT = {(19, 36): 4, (20, 43): 5, (20, 44): 5, (21, 50): 7, (21, 51): 10, (21, 52): 9}


def floors():
    source = (HERE.parents[2] / 'lean/MathProofs/Erdos151/RamseyEdges.lean').read_text()
    table = source.split('def coefficients', 1)[1].split('def entry', 1)[0]
    rows = [[0]]
    for k, stop in enumerate((3, 6, 9, 14, 18), 1):
        row = table.split(f'| {k} =>', 1)[1].split(']', 1)[0]
        lower = [int(x) for x in re.findall(r'\((\d+),', row)][:stop]
        assert len(lower) == stop
        rows.append(lower)
    return rows


FLOOR = floors()


def select(k, n, e):
    def options(slope):
        for d in range(min(k, n-1)+1):
            q = n-1-d
            if q >= len(FLOOR[k-1]):
                continue
            for b in range(FLOOR[k-1][q], min(e-d, q*(k-1)//2)+1):
                if n*(2*b+2*d*d-slope*d) <= 2*e*(n-slope):
                    yield d, q, b

    if k == 6:
        return list(options(ALT[n, e]))
    # The choice of slope only affects speed. Favor few, near-minimum cuts.
    return min((list(options(a)) for a in range(n+1)),
               key=lambda cuts: sum(3**(b-FLOOR[k-1][q]) for _, q, b in cuts))


def subsets(g, cap):
    for size in range(cap+1):
        for group in combinations(range(len(g)), size):
            z = sum(1 << x for x in group)
            if all(not g[x] & z for x in group):
                yield z


def extend(g, k, d, e):
    """Grow the rows in nondecreasing size. A core set U can miss at
    most k-|U| rows. When equality is reached all later rows must hit U.
    """
    n = len(g)
    rows = list(subsets(g, k-1))
    full = (1 << len(rows))-1
    sizes = [z.bit_count() for z in rows]
    by_vertex = [sum(1 << j for j, z in enumerate(rows) if z >> v & 1)
                 for v in range(n)]
    hits = []
    for mask in rows:
        hit = 0
        for v in range(n):
            if mask >> v & 1:
                hit |= by_vertex[v]
        hits.append(hit)
    # Bit i in limits[r] means row i, viewed as a test set, tolerates r misses.
    limits = [sum(1 << i for i, size in enumerate(sizes) if k-size == r)
              for r in range(k+1)]

    def grow(chosen, pool, remaining, limits):
        left = d-len(chosen)
        if not left:
            if remaining == 0:
                graph = list(g)
                for j, row in enumerate(chosen, n):
                    for v in range(n):
                        if row >> v & 1:
                            graph[v] |= 1 << j
                    graph.append(row | (1 << (n+d)))
                graph.append(((1 << d)-1) << n)
                yield tuple(graph)
            return
        while pool:
            bit = pool & -pool
            i = bit.bit_length()-1
            if sizes[i]*left > remaining:
                break
            if sizes[i] + (left-1)*(k-1) >= remaining:
                eligible = pool
                tight = limits[1] & ~hits[i]
                while tight and eligible:
                    eligible &= hits[(tight & -tight).bit_length()-1]
                    tight &= tight-1
                if eligible or left == 1:
                    new = [(a & hits[i]) | (b & ~hits[i])
                           for a, b in zip(limits, limits[1:]+[0])]
                    yield from grow(chosen+[rows[i]], eligible, remaining-sizes[i], new)
            pool ^= bit

    yield from grow([], full, e-d-sum(row.bit_count() for row in g)//2, limits)


@lru_cache(None)
def regenerate(k, n, e):
    if e == 0:
        return ((0,)*n,) if n <= k else ()
    assert k > 0
    family = set()
    for d, q, b in select(k, n, e):
        for core in regenerate(k-1, q, b):
            for g in extend(core, k, d, e):
                assert len(g) == n and sum(x.bit_count() for x in g) == 2*e
                assert max(x.bit_count() for x in g) <= k
                family.add(canonical(g))
    return tuple(sorted(family))


def main():
    # All triangle-free graphs on four vertices with cap two are the
    # matching, path and square, one at each of these three sizes.
    assert [len(regenerate(2, 4, e)) for e in (1, 2, 3, 4)] == [0, 1, 1, 1]
    total = 0
    for (q, b), slope in ALT.items():
        found = regenerate(6, q, b)
        assert found == catalogue(q, b, SLOPES[q, b])
        total += len(found)
        print(q, b, 'alternate slope', slope, 'matched', len(found), flush=True)
    assert total == 89


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
