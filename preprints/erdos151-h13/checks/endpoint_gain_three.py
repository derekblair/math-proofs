"""External exclusions of (3,23,39) and (3,24,39) at 128 through 132 edges.

Use §§182–195 for private rows, §469 for distance at a five, and the
new restoration floors in endpoint_gain. This search is independent
of the Lean source. A full run takes several minutes.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from endpoint_gain import floor
from five_load import BITS, MARKS, profiles
from five_rows import graphs, hits
from private_rows import PAIRS, compatible, distributions


def representatives(groups, sizes):
    # As in four_full, each duplicate has an explicit relabeling.
    seen = set()
    perms = [p for p in permutations(MARKS) if tuple(groups[a] for a in p) == groups]
    for labels in profiles(groups, sizes):
        key = min(tuple(sorted(sum(1 << p[a] for a in BITS[m]) for m in labels))
                  for p in perms)
        if key not in seen:
            seen.add(key)
            yield labels


def search(p, e):
    sizes = (3,)*(p-23)+(2,)*(54-2*p)
    weights = tuple(i-1 for i in sizes)
    z = range(len(sizes))
    groups = (p-20, 4, 4, 4, 4, 4)
    losses = 264-2*e
    assert sum(sizes)+p == 39 and len(sizes)+p == 31
    assert (p+3)*8+sum(9-i for i in sizes) == 2*e+losses
    stats = Counter()
    for labels in representatives(groups, sizes):
        stats['profiles'] += 1
        assert len(set(labels)) == len(labels)
        rows = [{i for i, m in enumerate(labels) if a in BITS[m]} for a in MARKS]
        lengths = [groups[a]+len(rows[a]) for a in MARKS]
        assert sum(lengths) == 39 and min(lengths) >= 6 and max(lengths) <= 8
        bonus, minima = 0, {}
        for a, b in PAIRS:
            n = 38-groups[a]-groups[b]-len(rows[a] | rows[b])
            assert n <= 28  # At most one triple, doubles distinct.
            gain = floor(n, min(lengths[a], lengths[b])) + 160-9*n
            bonus += gain
            minima[a, b] = minima[b, a] = 12+gain-(e-131)
        # H+d-R >= 520+9t-14s+B+G. Three blanks give d<=2. A
        # lost degree at a blank or singleton costs at least three
        # in G. No graph even has two spare units before charging G.
        target = 1+bonus
        for adj, H in graphs(labels, weights, target-2):
            stats['graphs'] += 1
            assert H+2-target <= 1
            for missed in combinations_with_replacement(z, losses):
                ds = tuple(9-s-missed.count(i) for i, s in enumerate(sizes))
                if min(ds) < 5:
                    continue
                required = target + 2*sum(s == 3 and ds[i] == 6 for i, s in enumerate(sizes))
                if H+2 < required:
                    continue
                if any(len(adj[x] & adj[y]) > ds[x]+ds[y]-10 for x, y in combinations(z, 2)):
                    continue
                # At a five, 2f >= 41-S. Distant vertices have degree
                # at most seven and share a mark by coverage away from
                # the root. Every low degree is in the positive graph.
                def distant(i):
                    return sum(j != i and j not in adj[i] and not adj[j] & adj[i]
                               and bool(labels[i] & labels[j]) for j in z)

                if any(2*distant(i) < 1+sum(8-ds[k] for k in adj[i]) for i in z if ds[i] == 5):
                    continue
                mins = {(a, b): m-sum(i in rows[a] | rows[b] for i in missed)
                        for (a, b), m in minima.items()}
                assert (sum(mins[q] for q in PAIRS)+e-p*8
                        - sum(s*d for s, d in zip(sizes, ds)) == required)
                for h in hits(weights, H+2-required):
                    hitcost = sum(t*u for t, u in zip(weights, h))
                    least = [max(3*(groups[a] == 4), 3-sum(h[j] for j in rows[a])) for a in MARKS]
                    for d in range(max(0, required-H+hitcost), 3):
                        surplus = H+d-hitcost-required
                        if sum(least)+2*d+sum(h) > 24:
                            continue
                        stats['d'] += 1
                        # Necessary incident row inequalities from §194.
                        amount = []
                        for a in MARKS:
                            base = 8*groups[a] + sum(ds[j]-h[j]+sum(weights[k] for k in adj[j])
                                                     for j in rows[a])
                            base -= sum(mins[a, b] for b in MARKS if b != a)
                            low = sum(weights[j] for j in z if j not in rows[a]
                                      and not adj[j] & rows[a])
                            amount.append(max(least[a], base+low-surplus))
                        for c in distributions(amount, 24-2*d-sum(h)):
                            stats['assignments'] += 1
                            assert not compatible(groups, labels, rows, adj, ds, d, h, c, mins, surplus)
    counts = tuple(stats[key] for key in ('profiles', 'graphs', 'd', 'assignments'))
    print(e, p, *counts, flush=True)
    assert counts == {(128, 24): (38, 45, 0, 0), (128, 23): (20, 261, 110, 0),
                      (129, 24): (38, 45, 0, 0), (129, 23): (20, 261, 5940, 322),
                      (130, 24): (38, 45, 7, 0), (130, 23): (20, 261, 19898, 7472),
                      (132, 24): (38, 45, 0, 0), (131, 24): (38, 45, 11, 35),
                      (132, 23): (20, 261, 342, 1512), (131, 23): (20, 261, 9240, 10668)}[e, p]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    print('edges, private, orbits, graphs, degree/blank choices, private assignments')
    for private in (24, 23):
        for edges in range(128, 133):
            search(private, edges)
    print('No compatible private rows for either three-blank profile at 39 incidences.')
