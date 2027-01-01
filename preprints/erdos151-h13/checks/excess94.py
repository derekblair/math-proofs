"""Necessary contacts at 129 edges when s + 2t + p = 74.

The first six bits of a vertex mask index the triples T. Bits 6 and 7
index the sevens S. A label mask instead indexes the six marks.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from five_load import BITS, BY_SIZE, MARKS, REVERSE
from joint_limits import current

POSITIONS = [tuple(i for i in range(8) if m >> i & 1) for m in range(256)]
PROFILES = ((3, 24, 44), (4, 22, 44), (4, 23, 43), (4, 24, 42),
            (5, 21, 43), (5, 22, 42), (6, 20, 42))


def union(masks):
    value = 0
    for m in masks:
        value |= m
    return value


def triples(tags=(), ties=range(5)):
    # As in §183, a lexicographically greatest matrix has both its
    # rows and its columns sorted, ones first. Allow repeated labels.
    if len(tags) == 6:
        if all(63-m in tags for m in tags):
            yield tags
        return
    for m in BY_SIZE[3]:
        if tags and REVERSE[m] > REVERSE[tags[-1]]:
            continue
        if any((m >> a) & 3 == 2 for a in ties):
            continue
        yield from triples(tags+(m,), [a for a in ties if (m >> a) & 3 in (0, 3)])


def patterns():
    for tags in triples():
        allowed = [(i, j) for i, j in combinations(MARKS, 2) if not tags[i] & tags[j]]
        for e in range(3, 6):
            for edges in combinations(allowed, e):
                adj = [0]*6
                for i, j in edges:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
                if not all(adj):
                    continue
                options = [b for b in range(64) if 2 <= b.bit_count() <= 5
                           and not any(b & adj[i] for i in BITS[b])]
                for x, y in product(options, repeat=2):
                    graph = [a | ((x >> i & 1) << 6) | ((y >> i & 1) << 7)
                             for i, a in enumerate(adj)] + [x, y]
                    if min(a.bit_count() for a in graph) < 2:
                        continue
                    # Eights missed by T hit both sevens.
                    missed = 2*e+x.bit_count()+y.bit_count()-10
                    assert missed >= 2
                    if missed+(x & y).bit_count() > 4 or missed+max(len(BITS[x]), len(BITS[y])) > 7:
                        continue
                    if any((graph[i] & graph[j]).bit_count() > 2+(i >= 6)+(j >= 6)
                           for i, j in combinations(range(8), 2)):
                        continue
                    yield tags, graph


def labels(tri, graph):
    choices = []
    for neighbors in graph[6:]:
        forbidden = union(tri[i] for i in BITS[neighbors])
        choices.append([m for m in range(64) if not m & forbidden and len(BITS[m]) <= 2])
    for a, b in product(*choices):
        if a > b:
            continue
        tags = tri+(a, b)
        rows = [sum(1 << i for i, m in enumerate(tags) if m >> j & 1) for j in MARKS]
        # g counts private vertices of degree eight only.
        ranges = []
        for j, r in enumerate(rows):
            before = sum(tags[i] == 1 << j for i in POSITIONS[r])
            limit = min(8, 3+union(tags[i] for i in POSITIONS[r]).bit_count())
            high = min(4-before, limit-r.bit_count())
            for mask in set(tags):
                if mask >> j & 1:
                    used = sum(tags[i] & mask == tags[i] for i in POSITIONS[r])
                    high = min(high, 3+len(BITS[mask])-used)
            ranges.append(range(max(0, 6-r.bit_count()), high+1))
        for profile in PROFILES:
            t, p, s = profile
            if s+t != 46+(a.bit_count() == 2)+(b.bit_count() == 2):
                continue
            for g in product(*ranges):
                if sum(g) == p-(a.bit_count() == 1)-(b.bit_count() == 1):
                    assert sum(g)+t-tags.count(0) == 26
                    yield profile, tags, rows, g


def pairs(s, tags, graph, rows, g):
    for i, j in combinations(MARKS, 2):
        a, b = rows[i], rows[j]
        u = g[i]+g[j]+(a | b).bit_count()
        if u < 10:
            return False
        # Only the exclusive parts of the rows can contribute edges.
        left, right = a & ~b, b & ~a
        bound = g[i]*g[j]+g[i]*right.bit_count()+g[j]*left.bit_count()
        bound += sum((graph[x] & right).bit_count() for x in POSITIONS[left])
        private = sum(tags[k].bit_count() == 1 for k in POSITIONS[(a | b) & 192])
        floor = (42, 49, 56, 65, 73, 84, 93)[16-u]
        if 129+s-9*u+bound+private < floor:
            return False
    return True


def contacts(t, tags, graph, rows, g):
    rem = [6+(i >= 6)-a.bit_count() for i, a in enumerate(graph)]
    for subset in range(1, 256):
        chosen = POSITIONS[subset]
        neighbors = union(graph[i] for i in chosen)
        if subset & neighbors:
            continue
        marks = union(tags[i] for i in chosen)
        cap = min(8, 3+len(BITS[marks]))-len(chosen)
        if cap < 0:
            return False
        if cap >= 7:
            continue
        # Nonneighbors with labels supported on marks have this cap.
        rest = POSITIONS[255 ^ subset ^ neighbors]
        count = t-tags.count(0)+sum(g[a] for a in BITS[marks])
        count += sum(tags[i] & marks == tags[i] for i in rest)
        room = sum(rem[i] for i in chosen)
        for a in BITS[63 ^ marks]:
            if not (63 & ~subset & ~rows[a]) and ((subset | rows[a]) & 192):
                # Every outside private of this mark must meet the
                # subset to receive at least two units of loss.
                count += g[a]
            else:
                # Each chosen vertex must see the absent mark.
                room -= sum(not graph[i] & rows[a] for i in chosen)
        if count > room+(0, 2, 5, 8, 13, 17, 22)[cap]:
            return False
    return True


def census():
    prior = {(t, p, s) for t, p, s in current(129)
             if s >= 40 and (s > 40 or t < 6 or (t == 6 and p <= 18))
             and (s > 41 or t <= 6) and (s+2*t+p != 74 or s <= 44)}
    assert len(prior) == 167
    assert sorted(v for v in prior if 2*v[0]+v[1]+v[2] == 74) == list(PROFILES)
    counts = Counter()
    for tri, graph in patterns():
        for profile, tags, rows, g in labels(tri, graph):
            counts[profile, 0] += 1
            if pairs(profile[2], tags, graph, rows, g):
                counts[profile, 1] += 1
                if contacts(profile[0], tags, graph, rows, g):
                    counts[profile, 2] += 1
                    # A blank seven would need all six full private
                    # groups as well as at least two triples.
                    if profile[1] < 24 or 0 not in tags:
                        counts[profile, 3] += 1
    print('profile, assignments, after pairs, after contacts, after full groups')
    expected = [(8, 8, 0, 0), (24, 16, 0, 0), (224, 224, 0, 0), (2738, 2738, 974, 174),
                (232, 96, 0, 0), (2616, 1168, 0, 0), (1152, 240, 0, 0)]
    for profile, row in zip(PROFILES, expected, strict=True):
        result = tuple(counts[profile, i] for i in range(4))
        assert result == row
        print(profile, *result)
    assert len(prior)-sum(counts[v, 3] == 0 for v in PROFILES) == 161


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    census()
