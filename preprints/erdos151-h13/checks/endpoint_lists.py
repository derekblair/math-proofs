"""Check the weighted near-equality lemma by expansion to nine and ten vertices.

Then check the four-mark surplus and both endpoint lists independently
of the Lean proofs. Counts are necessary conditions, not graph witnesses.
"""
from itertools import combinations, product
from pathlib import Path
from collections import Counter
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from mark_sums import charge, copies, margin, triples
from seven_extensions import LINES


def heavy_graphs(n):
    """Fix a maximum degree vertex 0, then its neighborhood 1,...,d.
    The remaining at most four vertices induce an arbitrary triangle-free
    graph. Each vertex of the neighborhood independently sees an independent
    subset there. Keep the full labeled order in both parts.
    """
    minimum = n*n//4-1
    for d in range((2*minimum+n-1)//n, n):
        rest = tuple(range(d+1, n))
        edges = list(combinations(rest, 2))
        for bits in range(1 << len(edges)):
            internal = [0]*n
            for j, (u, v) in enumerate(edges):
                if bits >> j & 1:
                    internal[u] |= 1 << v
                    internal[v] |= 1 << u
            if any(internal[u] >> v & 1 and internal[u] & internal[v] for u, v in edges):
                continue
            choices = [m << (d+1) for m in range(1 << len(rest))]
            choices = [m for m in choices if all(
                not (m >> u & 1 and m >> v & 1 and internal[u] >> v & 1) for u, v in edges)]
            biggest = max(m.bit_count() for m in choices)

            def visit(y, g, count):
                if count + (d-y+1)*biggest < minimum:
                    return
                if y > d:
                    yield g
                    return
                for m in choices:
                    h = g.copy()
                    h[0] |= 1 << y
                    h[y] = m | 1
                    for z in rest:
                        if m >> z & 1:
                            h[z] |= 1 << y
                    if all(h[z].bit_count() <= d for z in rest):
                        yield from visit(y+1, h, count+m.bit_count())

            yield from visit(1, internal, d+bits.bit_count())


def fails_common(g):
    for mask in range(1 << len(g)):
        if mask.bit_count() < 3:
            continue
        common = (1 << len(g))-1
        for i in range(len(g)):
            if mask >> i & 1:
                if g[i] & mask:
                    break
                common &= g[i]
        else:
            if not common:
                return mask
    return None


def heavy_check():
    for n, expected in [(9, {(5, 19): 15, (5, 20): 1}),
                        (10, {(5, 24): 20, (5, 25): 1, (6, 24): 1})]:
        # A balanced complete bipartite graph missing two edges at
        # the same vertex has a mixed independent triple.
        test = [(1 << n)-32]*5 + [31]*(n-5)
        for i in [5, 6]:
            test[0] ^= 1 << i
            test[i] ^= 1
        assert fails_common(test)
        counts = Counter()
        for graph in heavy_graphs(n):
            assert all(not (graph[i] & graph[j]) for i, j in combinations(range(n), 2)
                       if graph[i] >> j & 1)
            assert fails_common(graph) is None
            counts[graph[0].bit_count(), sum(x.bit_count() for x in graph)//2] += 1
        assert counts == expected, counts
        print(n, 'degree, edges, fixed-neighborhood graphs', sorted(counts.items()))


def pair_check():
    source = (HERE.parents[2]/'lean/MathProofs/Erdos151/RamseyEdges.lean').read_text()
    row = source.split('def coefficients', 1)[1].split('| 7 =>', 1)[1].split(']', 1)[0]
    floors = [int(x) for x in re.findall(r'\((\d+),', row)][:25]
    for n, e, _ in LINES:
        assert n == len(floors)
        floors.append(e+1)
    bonus = [b+187-10*n for n, b in enumerate(floors[:29])]
    assert min(bonus[:26]) == 1 and bonus[26:] == [0, 0, 0]
    for i, d in product(range(7), range(9)):
        if 6 <= d+i <= 9:
            slack = 9-i-(i == 0)-d
            assert (10-i)*copies(i)+d*charge(i)+9*slack >= 141-22*i+9*(i == 0)+3*(i == 1)
    for t, p in [(5, 23), (6, 19)]:
        need = 2589+9*t+3*p-(14*131+22*38+9*(306-262-38-t)+t)
        assert need == (38+t-34)**2//4-1
    # A multiple label avoiding all multiple labels of a long mark
    # gives a pair of disjoint rows for every mark on that label.
    runs = 0
    for sizes in product(range(6, 9), repeat=6):
        if sum(sizes) != 38:
            continue
        for a in range(6):
            if sizes[a] < 7:
                continue
            assert sizes[a]-4 >= 3
            for label in range(64):
                if label >> a & 1 or label.bit_count() < 2:
                    continue
                orders = [38-sizes[a]-sizes[b] for b in range(6) if label >> b & 1]
                assert sum(bonus[n] for n in orders) >= 2
                runs += 1
    print('row lengths, high mark and avoiding label', runs, 'surplus at 22 to 28', bonus[22:])


def endpoints():
    src = (HERE.parents[2]/'lean/MathProofs/Erdos151/RamseyEndpointLists.lean').read_text()
    excluded = {(131, 6, 19, 38), (131, 5, 23, 38)}
    for e, count in [(131, 42), (132, 7)]:
        block = src.split(f'def at{e} :', 1)[1].split(']', 1)[0]
        listed = [tuple(map(int, m)) for m in re.findall(r'\((\d+),(\d+),(\d+)\)', block)]
        before = {u for u in triples(e) if margin(e, *u)+min(0, 4*u[0]-u[0]**2) >= 0}
        after = [u for u in before if (e, *u) not in excluded]
        assert sorted(after) == listed and len(listed) == count
        # Use only the weaker scalar hypotheses of MarkSums.endpoint.
        simple = []
        for t, p, s in product(range(9), range(25), range(36, 45)):
            if 2*e > 238+t+p or 2*e+s+t > 306 or s+2*t+p < 68:
                continue
            rate = 7 if s+2*t+p == 68 else 10
            upper = 56*e+88*s+4*rate*(306-2*e-s-t)+(s+t-34)**2
            if 4*(2589+9*t+3*p) <= upper+min(t*t, 4*t) and (e, t, p, s) not in excluded:
                simple.append((t,p,s))
        assert simple == listed
        print('edges', e, 'before', len(before), 'after', count,
              'by blanks', sorted(Counter(t for t, _, _ in simple).items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    heavy_check()
    pair_check()
    endpoints()
