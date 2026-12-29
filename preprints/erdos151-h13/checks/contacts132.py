"""Exact nonnegative combinations of contact inequalities.

Each certificate is a list of (zero-based row index, positive multiplier)
pairs. All variables count edges and are nonnegative integers. A combined
left side with no positive coefficient cannot reach a positive right side.
The last step for family 9 uses the independent check in triangle93.cpp.
"""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from six_contacts93 import MARKS, survivors, reverse


def ge(names, rhs):
    return Counter(names), rhs


def le(names, rhs):
    return {x: -a for x, a in Counter(names).items()}, -rhs


def private(a, b):
    return f'e{min(a,b)}{max(a,b)}'


def contacts(labels, adj):
    """Rows in the order used by the integer certificates."""
    doubles = range(8)
    rows = [[i for i in doubles if a in labels[i]] for a in MARKS]
    result = []

    def equal(xs, n):
        result.extend((ge(xs, n), le(xs, n)))

    for i, pair in enumerate(labels):
        other = [a for a in MARKS if a not in pair]
        equal([f'h{i}']+[f'x{i}{a}' for a in other], 7-adj[i].bit_count())
        result.append(le([f'h{i}'], 2))
        for a in other:
            # The seven neighbors must use all four available marks.
            if all(not (adj[i] >> j & 1) for j in rows[a]):
                result.append(ge([f'x{i}{a}'], 1))
            result.append(le([f'h{i}', f'x{i}{a}'], 4))
        for j in range(i):
            if adj[i] >> j & 1:
                for a in other:
                    if a not in labels[j]:
                        result.append(le([f'x{i}{a}', f'x{j}{a}'], 4))
        for a, b in combinations(other, 2):
            result.append(le([f'x{i}{a}', f'x{i}{b}'], 4 if (a, b) in labels else 5))

    result.append(le([f'u{a}' for a in MARKS]+[f'h{i}' for i in doubles], 16))
    for a in MARKS:
        equal([f'u{a}']+[private(a, b) for b in MARKS if b != a]+
              [f'x{i}{a}' for i in doubles if a not in labels[i]], 32)
        result.append(ge([f'u{a}'], 2))
        for b in MARKS:
            if a != b:
                # Every private vertex uses all five other marks on its neighbors.
                result.append(ge([private(a, b)]+[f'x{i}{a}' for i in rows[b]
                                                  if a not in labels[i]], 4))
    for a, b in combinations(MARKS, 2):
        e = private(a, b)
        result.append(ge([e], 3))
        if (a, b) in labels:
            for c in (a, b):
                result.append(ge([e, f'u{c}', f'h{labels.index((a,b))}'], 8))
        if min(len(rows[a]), len(rows[b])) == 2:
            cross = sum(adj[i] >> j & 1 for i in rows[a] for j in rows[b])
            linked = (a, b) in labels and len(rows[a]) == len(rows[b]) == 2
            xs = [e]+[f'x{i}{a}' for i in rows[b] if a not in labels[i]]
            xs += [f'x{i}{b}' for i in rows[a] if b not in labels[i]]
            result.append(ge(xs, 12+int(linked)-cross))

    triangles = []
    for k in (3, 4):
        for marks in combinations(MARKS, k):
            local = [i for i in doubles if set(labels[i]) <= set(marks)]
            for size in range(1, len(local)+1):
                for selected in combinations(local, size):
                    if any(adj[i] >> j & 1 for i, j in combinations(selected, 2)):
                        continue
                    rest = sum(i not in selected and all(not (adj[i] >> j & 1)
                               for j in selected) for i in local)
                    xs = [f'h{i}' for i in selected]+[f'x{i}{a}' for i in selected
                                                      for a in marks if a not in labels[i]]
                    if k == size == 3:
                        triangles.append(xs)
                    limit = [0, 2, 5, 8, 13, 17, 22, 28][k+3-size]
                    demand = 4*k+2+rest-limit
                    if demand > 0:
                        result.append(ge(xs, demand))
    return result, triangles


def problems():
    for ix, labels, adj in survivors():
        rows, triangles = contacts(labels, adj)
        key = str(ix)+'-'+'-'.join(map(str, adj))
        if ix == 7:
            yield key, rows
            continue
        assert ix == 9 and labels == ((0, 1), (0, 2), (0, 3), (1, 2),
                                      (1, 4), (3, 4), (3, 5), (4, 5))
        # Integer cuts. Test the negation of each claim before adding it.
        yield key+'/groups', rows+[ge(['u2', 'u5'], 5)]
        rows.append(le(['u2', 'u5'], 4))
        for i in (0, 5):
            yield key+f'/miss{i}', rows+[le([f'h{i}'], 0)]
            rows.append(ge([f'h{i}'], 1))
        for i in (1, 3, 6, 7):
            yield key+f'/hit{i}', rows+[ge([f'h{i}'], 1)]
            rows.append(le([f'h{i}'], 0))
        assert len(triangles) == 2
        # At both sixes f=7. Section 715 forces equality for the partners.
        for a in (2, 5):
            assert sum(adj[i].bit_count() for i, p in enumerate(labels) if a in p) == 7
        yield key+'/triangles', rows+[ge(xs, 7) for xs in triangles]


def verify(rows, certificate):
    total = Counter()
    rhs = 0
    for i, weight in certificate:
        assert type(i) is int and 0 <= i < len(rows)
        assert type(weight) is int and weight > 0
        row, b = rows[i]
        for x, a in row.items():
            total[x] += weight*a
        rhs += weight*b
    assert max(total.values(), default=0) <= 0 and rhs > 0


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    reverse()
    file = Path(__file__).with_suffix('.json')
    certs = json.loads(file.read_text())
    count = len(certs)
    for key, rows in problems():
        verify(rows, certs.pop(key))
    assert count == 72 and not certs
    print(count, 'integer certificates, 8 + 8 graphs excluded using triangle93')
