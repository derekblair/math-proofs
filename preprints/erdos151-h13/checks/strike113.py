"""Reduce the extended 18/30 trace to six unrooted supergraphs.
Check every one-edge deletion, including edges outside the restored rows.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import canonical_order, vertices, valid
from tight_chain import build
from strike108 import independent


def classes(lines):
    counts, shrunk, cuts = Counter(), Counter(), Counter()
    for raw in lines:
        data = list(map(int, raw.split()))
        assert len(data) == 33
        table, rows = data[:26], data[26:]
        assert table[25] == (1<<25) - (1<<18)
        assert sum((v & ((1<<18)-1)).bit_count() for v in table[:18]) == 60
        assert all(r.bit_count() == 7 for r in rows)
        g = build(table, rows)
        assert len(g) == 34 and valid(g, 8, 132)
        rep, perm = canonical_order(g)
        assert sorted(perm) == list(range(34))
        assert all(rep[i] == sum(1<<j for j,y in enumerate(perm) if g[x] >> y & 1)
                   for i,x in enumerate(perm))
        counts[rep] += 1
        for i,r in enumerate(rows, 26):
            for j in vertices(r):
                if independent(g, ((1<<34)-1) & ~(g[i] | g[j]), 7):
                    continue
                h = list(g)
                h[i] ^= 1<<j
                h[j] ^= 1<<i
                shrunk[canonical_order(h)[0]] += 1
                cuts[131-max(sum(h[v].bit_count() for v in vertices(row))
                             for row in h if row.bit_count() == 8)] += 1
    assert len(counts) == 6 and sum(counts.values()) == 256
    assert cuts == {67:288,68:480} and len(shrunk) == 5
    return counts, shrunk, cuts


def certificate(counts):
    data, exceptions, total = [], [], 0
    for g in sorted(counts):
        light = [i for i,row in enumerate(g) if row.bit_count() == 8 and
                 sum(g[v].bit_count() for v in vertices(row)) >= 63]
        edges = {(a,b) for a,b in combinations(range(34),2) if g[a] >> b & 1}
        total += len(edges)
        witness = []
        # Greedily cover edges by witnesses whose closed neighborhoods avoid both ends.
        while edges:
            def hit(i):
                return {(a,b) for a,b in edges if i not in (a,b) and not g[i] & ((1<<a)|(1<<b))}
            i = max(light, key=lambda i:len(hit(i)))
            if not hit(i):
                break
            witness.append(i)
            edges -= hit(i)
        nine = []
        for a,b in sorted(edges):
            assert not nine
            pool = ((1<<34)-1) & ~(g[a]|g[b])
            seven = next(t for t in combinations(vertices(pool),7) if
                         all(not (g[x]>>y & 1) for x,y in combinations(t,2)))
            nine = [a,b,*seven]
            exceptions.append((a,b,nine))
        data.append(f'({list(g)}, {witness}, {nine})')
    assert total == 792 and len(exceptions) == 1
    return '[\n    ' + ',\n    '.join(data) + ']', exceptions


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:] not in ([], ['--emit']):
        raise SystemExit('usage: python3 -IB strike113.py [--emit] < extended')
    counts, shrunk, cuts = classes(sys.stdin)
    body, exceptions = certificate(counts)
    if len(sys.argv) == 2:
        print(body)
    else:
        path = Path(__file__).resolve().parents[3]/'lean/MathProofs/Erdos151/RamseyStrike113.lean'
        assert path.read_text().split('def tables : List Entry :=\n',1)[1].split('\n\n',1)[0] == body
        print('18/30 trace matches Lean', sha256(body.encode()).hexdigest())
        print('132 edges, multiplicities in table order', [counts[g] for g in sorted(counts)])
        print('all 792 edges, 791 untouched witnesses, independent nine for', exceptions)
        print('row removals retaining cap eight', sum(shrunk.values()), sorted(shrunk.values()))
        print('minimum cuts and multiplicities', sorted(cuts.items()))
