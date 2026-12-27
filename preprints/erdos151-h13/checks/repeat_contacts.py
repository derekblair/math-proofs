"""Replay the one-double fork and the three triples at 39 incidences."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from count_triples import triples
from missed_pair import current as before, stayed
from triple_partitions import external_pass


def leaf_groups():
    # Fix the center on 012. Choose two different partitions for the
    # isolated edges, with each edge ordered. A double pays positive spare.
    for e in (127, 128, 129):
        budget = 258-2*e
        for u, v in product(range(budget+1), repeat=2):
            if min(u, v) >= 129-e and u+v <= budget:
                assert u+v == budget
    marks = frozenset(range(6))
    center = frozenset(range(3))
    leaf = marks-center
    sides = [frozenset(x) for x in combinations(marks, 3)]
    pairs = [frozenset(x) for x in combinations(marks, 2)]
    sets = [frozenset(x) for k in range(1, 7) for x in combinations(marks, k)]
    counts = Counter()
    trials = 0
    for a, b in product(sides, repeat=2):
        if a in (center, leaf) or b in (center, leaf, a, marks-a):
            continue
        ends = (a, marks-a, b, marks-b)
        for d in pairs:
            trials += 1
            if not all(d <= z or d.isdisjoint(z) for z in ends):
                continue
            labels = (center, leaf, leaf, d) + ends
            # A row inside K has cap min(8,3+|K|). Allow each private
            # group to reach its own maximum independently.
            sizes = {m: min(min(8, 3+len(k))-sum(m in z and z <= k for z in labels)
                            for k in sets if m in k) for m in marks}
            if d <= center:
                hit = [z for z in ends if d.isdisjoint(z)]
                shared = leaf.intersection(*hit)
                assert len(hit) == 2 and shared and max(sizes[m] for m in shared) <= 3
            else:
                assert max(sizes[m] for m in d & leaf) <= 3
            assert sum(sizes.values()) <= 23
            counts[sum(sizes.values())] += 1
    assert trials == 4320 and counts == {22: 216, 23: 360}
    print('fork trials', trials, 'private ceilings', sorted(counts.items()))


def supports():
    # Adjoin each independent neighborhood on the preceding vertices.
    adj = [0]*7
    thin = Counter()
    viable = Counter()
    charges = [q for q in product((0, 1), repeat=3) if 1 <= sum(q) <= 2]
    endpoints = list(combinations(range(7), 2))

    def inspect():
        edges = [(u, v) for u, v in combinations(range(3), 2) if adj[u] >> v & 1]
        k = len(edges)
        thin[k] += 1
        hits = [r >> 3 for r in adj[:3]]
        h = sum(x.bit_count() for x in hits)
        mass = sum((x >> 3).bit_count() for x in adj[3:])
        w = 4*(h+2*k)+mass
        for q in charges:
            if w < 32 + 4*sum(q):
                continue
            # Permit degree seven on every double. Smaller degrees only
            # strengthen the common-neighbor test.
            allowances = q+(2,)*4
            if any((adj[i] & adj[j]).bit_count() > allowances[i]+allowances[j]
                   for i, j in endpoints):
                continue
            viable[k, sum(q)] += 1
            if k == 2:
                # All touched doubles must fit the path partition.
                touched = (hits[0] | hits[1] | hits[2]).bit_count()
                assert 39 > 36+2*(4-touched)
            elif k == 1:
                # Repeats with both endpoints would require disjoint
                # pairs inside the same three marks.
                a, c = edges[0]
                b = 3-a-c
                assert hits[a] & hits[b] and hits[c] & hits[b]
            else:
                raise AssertionError('independent triples reached the required weight')

    def extend(v):
        if v == 7:
            inspect()
            return
        for mask in range(1 << v):
            selected = [i for i in range(v) if mask >> i & 1]
            if any(adj[i] & mask for i in selected):
                continue
            adj[v] = mask
            for i in selected:
                adj[i] |= 1 << v
            extend(v+1)
            for i in selected:
                adj[i] ^= 1 << v
        adj[v] = 0

    extend(0)
    assert thin == {0: 38740, 1: 58482, 2: 36279} and sum(thin.values()) == 133501
    assert viable == {(1, 1): 216, (1, 2): 72, (2, 1): 4596, (2, 2): 666}
    print('triangle-free by edges among triples', sorted(thin.items()))
    print('before partition tests by edges and charges', sorted(viable.items()))


def current(e):
    # Direct count, starting with the coarse inventory.
    for t, p, s in triples(e):
        if not stayed(e, t, p, s):
            continue
        if s+2*t+p == 75:
            if e == 127 and t+p <= 23 and (t, p, s) != (6, 17, 46):
                continue
            if e >= 128 and t+p <= 26 and p > 23:
                continue
        if t == 5 and s == 39 and p > 21:
            continue
        yield t, p, s


def census():
    after, external = [], []
    fork = 0
    for e in range(126, 131):
        old = set(before(e))
        new = set(current(e))
        expected = {(2, 24, 47)} if e == 128 else {(5, 22, 39)} if e >= 129 else set()
        assert expected <= old and new == old-expected and all(map(external_pass, expected))
        after.append(len(new))
        external.append(sum(map(external_pass, new)))
        fork += sum(e >= 128 and 2*t+p+s == 75 for t, p, s in new)
        print(e, 'removed', sorted(expected))
    assert after == [410, 395, 312, 203, 95] and sum(after) == 1415
    assert external == [408, 393, 310, 202, 95] and sum(external) == 1408
    assert fork == 17
    print('source', after, sum(after), 'external', external, sum(external), 'fork', fork)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    leaf_groups()
    supports()
    census()
