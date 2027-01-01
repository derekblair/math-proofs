"""Exclude five blanks, 20 private vertices and 39 incidences at 131 edges."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from five_load import BITS, MARKS, profiles, lower
from private_rows import PAIRS, compatible, distributions


def graphs(labels, weights, bound):
    """Branch on triangles and excessive sets of common neighbors.
    Once neither remains, include the graph and recurse on every deletion.
    """
    seen = set()
    indices = range(len(labels))
    pairs = list(combinations(indices, 2))
    edges = frozenset((i, j) for i, j in pairs if not labels[i] & labels[j])

    def visit(edges, total):
        if total < bound or edges in seen:
            return
        seen.add(edges)
        adj = [set() for _ in indices]
        for i, j in edges:
            adj[i].add(j)
            adj[j].add(i)
        for i, j in sorted(edges):
            common = adj[i] & adj[j]
            if common:
                k = min(common)
                lose = [(i, j), (i, k), (j, k)]
                break
        else:
            for i, j in pairs:
                cap = 6-weights[i]-weights[j]
                common = adj[i] & adj[j]
                if len(common) > cap:
                    lose = [(a, b) for a in (i, j) for b in sorted(common)[:cap+1]]
                    break
            else:
                yield adj, total
                lose = sorted(edges)
        for i, j in lose:
            yield from visit(edges-{(min(i, j), max(i, j))}, total-weights[i]*weights[j])

    yield from visit(edges, sum(weights[i]*weights[j] for i, j in edges))


def hits(weights, budget):
    """Blank neighbors of any vertex form an independent set of at most three."""
    if not weights:
        yield ()
        return
    w = weights[0]
    for n in range(min(3, budget//w)+1):
        for rest in hits(weights[1:], budget-w*n):
            yield (n,)+rest


def scan():
    sizes = (3,)+(2,)*8
    weights = tuple(i-1 for i in sizes)
    degrees = tuple(9-i for i in sizes)
    assert sum(sizes)+20 == 39 and sum(degrees)+8*25 == 262
    # The row-pair surplus is H+J-21 minus the extra floor costs.
    assert 15*12+131-20*8-sum(i*d for i, d in zip(sizes, degrees)) == 21
    stats = Counter()
    for groups in combinations_with_replacement(range(5), 6):
        if sum(groups) != 20:
            continue
        for labels in profiles(groups, sizes):
            stats['profiles'] += 1
            rows = [{i for i, m in enumerate(labels) if a in BITS[m]} for a in MARKS]
            # If a double occurs at least twice, two copies already
            # lower the cap on their two groups and missed blanks to three.
            repeated = [(i, j, sum(groups[a] for a in BITS[labels[i]])-3)
                        for i, j in combinations(range(1, 9), 2) if labels[i] == labels[j]]
            minima = {}
            for a, b in PAIRS:
                n = 38-groups[a]-groups[b]-len(rows[a] | rows[b])
                assert n >= 22
                if n > 28:
                    break
                gain = (42, 49, 56, 65, 74, 83, 93)[n-22]-(9*n-160)
                minima[a, b] = minima[b, a] = 12+gain
            else:
                gain = sum(minima[pair]-12 for pair in PAIRS)
                need = 21+gain
                # The lower bound of §182 includes the cost of repeated pairs.
                threshold = lower(groups, labels)+gain
                for adj, H in graphs(labels, weights, threshold):
                    stats['graphs'] += 1
                    # 2d <= 10-f+sum(w h) and H+d-sum(w h) >= need.
                    for h in hits(weights, 10-groups.count(4)+2*(H-need)):
                        if any(h[i]+h[j] < debt for i, j, debt in repeated):
                            continue
                        cost = sum(w*n for w, n in zip(weights, h))
                        # For size three use §61. For every row count
                        # the five required contacts, including larger labels.
                        minimum = [max((0, 0, 0, 3, 6)[groups[a]], 5-sum(h[i] for i in rows[a]))
                                   for a in MARKS]
                        for d in range(max(2, need-H+cost), 7):
                            surplus = H+d-cost-need
                            for c in distributions(minimum, 40-2*d-sum(h)):
                                stats['assignments'] += 1
                                if compatible(groups, labels, rows, adj, degrees,
                                              d, h, c, minima, surplus):
                                    raise AssertionError((groups, labels, adj, d, h, c, surplus))
    print('profiles, positive graphs, assignments')
    print(stats['profiles'], stats['graphs'], stats['assignments'])
    assert stats == {'profiles':11767, 'graphs':1676, 'assignments':4746}
    print('no compatible private-group rows at (5,20,39)')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    scan()
