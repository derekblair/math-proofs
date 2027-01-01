"""Check both remaining 126-edge cases with no unused degrees and excess six.

Keep equal labels as distinct vertices. Use triple orbits from high_six,
then test possible triple graphs before enumerating the eight doubles.
No Lean results or graph catalogues are inputs.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from high_six import MARKS, PAIRS, representatives, current as before
from triple_partitions import external_pass

REMOVED = {(7, 13, 47), (8, 12, 46)}


def current(e):
    for row in before(e):
        if e != 126 or row not in REMOVED:
            yield row


@lru_cache(None)
def private_room(group):
    # For any set containing the mark, its private vertices and
    # all row entries contained in that set are independent. Sets
    # missing the mark give only the redundant bound of four or more.
    cap = min(4, 8-len(group))
    for mask in range(1, 64):
        if 3+mask.bit_count() < cap+len(group):
            cap = min(cap, 3+mask.bit_count()-sum(v & mask == v for v in group))
    return cap


def lengths(labels):
    for a in MARKS:
        group = tuple(v for v in labels if v & a)
        yield max(6, len(group)), len(group)+private_room(group)


def restores(labels, bounds, s):
    # At equality every vertex carrying i marks has degree 9-i.
    # If two rows share c members, only edges between the exclusive
    # parts can survive inside their union. Allow all those edges.
    common = {(a, b): sum(v & MARKS[a] != 0 and v & MARKS[b] != 0 for v in labels)
              for a, b in combinations(range(6), 2)}
    for sizes in product(*(range(lo, hi+1) for lo, hi in bounds)):
        if sum(sizes) != s:
            continue
        for (a, b), c in common.items():
            u = sizes[a]+sizes[b]-c
            n = 38-u
            if n > 28:
                break
            floor = (42, 49, 56, 65, 73, 83, 93)[n-22]
            if 126+s-9*u+(sizes[a]-c)*(sizes[b]-c) < floor:
                break
        else:
            return True
    return False


def triple_graphs(ts):
    # For m unordered triple edges, L triple-double edges and N the
    # ordered edge count on doubles, the twenty other vertices need
    # 60 <= 2*(36-2*m-L)+56-L-N. Also 4*m+L >= 30, so m >= 3.
    edges = [(i, j) for i, j in combinations(range(6), 2) if not ts[i] & ts[j]]
    for m in range(3, len(edges)+1):
        for chosen in combinations(edges, m):
            adj = [set() for _ in ts]
            for i, j in chosen:
                adj[i].add(j)
                adj[j].add(i)
            if any(len(a & b) > 2 for a, b in combinations(adj, 2)):
                continue
            need = [max(0, 5-2*len(a)) for a in adj]
            limit = 68-4*m-3*sum(need)
            if limit < 0:
                continue
            # Each triple needs its own pool of doubles. The pools of
            # two triples must also suffice jointly, allowing at most
            # two common neighbors including those already in the graph.
            requests = Counter()
            for t, n in zip(ts, need):
                requests[t, t] = max(requests[t, t], n)
            for i, j in combinations(range(6), 2):
                n = need[i]+need[j]-2+len(adj[i] & adj[j])
                key = ts[i], ts[j]
                requests[key] = max(requests[key], n)
            yield limit, [(a, b, n) for (a, b), n in requests.items() if n]


def enumerate_labels():
    counts = Counter()
    rows, tried, within, left = (Counter() for _ in range(4))
    for ts in representatives():
        counts['orbits'] += 1
        graphs = list(triple_graphs(ts))
        if not graphs:
            continue
        counts['retained'] += 1
        counts['graphs'] += len(graphs)
        upper = max(limit for limit, _ in graphs)
        # Even allowing every disjoint triple as a neighbor, a double
        # needs low[d] other doubles. Its incident edges count twice in N.
        low = {d: max(0, 4-2*sum(not d & t for t in ts)) for d in PAIRS}
        alphabet = [d for d in PAIRS if 2*low[d] <= upper]
        limits = [(5-2*ts.count(63-t), t) for t in set(ts) if ts.count(63-t) < 3]
        limits.sort(reverse=True)
        counts['lists'] += comb(len(alphabet)+7, 8)
        for ds in combinations_with_replacement(alphabet, 8):
            minimum = sum(map(low.get, ds))
            if minimum > upper:
                continue
            if any(sum(not d & t for d in ds) < n for n, t in limits):
                continue
            if any(low[d] and low[d] > sum(not d & e for e in ds) for d in set(ds)):
                continue
            counts['capacity'] += 1
            bounds = list(lengths(ts+ds))
            if any(lo > hi for lo, hi in bounds):
                continue
            for s in (47, 46):
                if not sum(lo for lo, _ in bounds) <= s <= sum(hi for _, hi in bounds):
                    continue
                rows[s] += 1
                for limit, requests in graphs:
                    tried[s] += 1
                    if minimum > limit:
                        continue
                    if any(sum(not d & a or not d & b for d in ds) < n for a, b, n in requests):
                        continue
                    within[s] += 1
                    if restores(ts+ds, bounds, s):
                        left[s] += 1
                    else:
                        assert s == 46 and max(sum(v & d == d for v in ts+ds) for d in PAIRS) == 5
    assert counts == dict(orbits=410, retained=25, graphs=778, lists=4186921, capacity=30740)
    assert (rows[47], tried[47], within[47], left[47]) == (21, 105, 0, 0)
    assert (rows[46], tried[46], within[46], left[46]) == (936, 37372, 8, 0)
    print('triple orbits, retained, graphs, double lists, capacity',
          counts['orbits'], counts['retained'], counts['graphs'], counts['lists'], counts['capacity'])
    print('incidences, lists with room, graph choices, within demands, survivors')
    for s in (47, 46):
        print(s, rows[s], tried[s], within[s], left[s])


def sparse():
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        assert new <= old and old-new == (REMOVED if e == 126 else set())
        assert all(map(external_pass, old-new))
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
    assert not any(s+t == 54 and s+2*t+p == 74 for t, p, s in current(126))
    assert source == [398, 387, 304, 197, 91] and sum(source) == 1377
    assert external == [397, 385, 302, 196, 91] and sum(external) == 1371
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    enumerate_labels()
    sparse()
