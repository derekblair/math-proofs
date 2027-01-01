"""Compare the actual pocket outputs with two layouts and test six spokes.

Use --full to regenerate the eighteen outputs with all the gap joins.
The quick replay uses the recorded masks. Bit 0 denotes vertex 0.
"""
from ast import literal_eval
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import short_pockets as pockets


def isom(g, h):
    def refine(graph, colors):
        return [(colors[i], tuple(sorted(v for j,v in enumerate(colors) if row >> j & 1)))
                for i,row in enumerate(graph)]

    def visit(x, y):
        while True:
            l, r = refine(g, x), refine(h, y)
            if sorted(l) != sorted(r):
                return None
            index = {v:k for k,v in enumerate(sorted(set(l)))}
            a, b = [list(map(index.get, z)) for z in (l,r)]
            if len(set(x)) == len(index):
                break
            x, y = a, b
        if len(index) == len(x):
            return [b.index(t) for t in a]
        _, v = min((a.count(v),v) for v in index.values() if a.count(v)>1)
        a[a.index(v)] = len(index)
        for j,z in enumerate(b):
            if z == v:
                c = b.copy()
                c[j] = len(index)
                if p := visit(a,c):
                    return p
        return None

    return visit([0]*26, [0]*26)


def test(g):
    assert len(g) == 26 and sum(map(int.bit_count,g)) == 158
    assert pockets.triangle_free(g) and pockets.within_cap(g,7)
    sevens = [m for m in pockets.independent_masks(g) if m.bit_count() == 7]
    rows = list(pockets.maximal_rows(g))
    assert len(rows) == len(set(rows)) and set(sevens) <= set(rows)
    sig = sorted((sum(1<<i for i,m in enumerate(sevens) if not m&r)
                  for r in rows), key=int.bit_count)
    assert sig[0]  # Even repetitions conflict.

    sizes = Counter()

    def pack(pool, d):
        sizes[d] += 1
        for i,s in enumerate(pool):
            pack([t for t in pool[i+1:] if not t&s], d+1)

    pack(sig,0)
    assert max(sizes) == 5 and sizes[2] == sum(not s&t for s,t in combinations(sig,2))
    return len(sevens),*(sizes[i] for i in range(7))


def main(full):
    graphs = [tuple(map(int,r.split())) for r in
              Path(__file__).with_suffix('.txt').read_text().splitlines()]
    assert len(graphs) == 18
    reps = (graphs[0],graphs[10])
    source = (Path(__file__).resolve().parents[3] / 'lean' / 'MathProofs' /
              'Erdos151' / 'RamseyContact109.lean').read_text()
    for name,g in zip(('first','second'),reps):
        literal = source.split('def '+name+' : List ℕ :=',1)[1].split(']',1)[0]+']'
        assert tuple(literal_eval(literal.strip())) == g
    counts = Counter()
    for g in graphs:
        assert len(g) == 26
        matches = []
        for k,h in enumerate(reps):
            p = isom(g,h)
            if p:
                assert sorted(p) == list(range(26))
                assert all(0 <= m < (1<<26) and
                           sum(1<<p[j] for j in range(26) if m>>j&1) == h[p[i]]
                           for i,m in enumerate(g))
                matches.append(k)
        k, = matches
        counts[k] += 1
    print('layout multiplicity sevens packs of sizes 0 through 6')
    for k,g in enumerate(reps):
        data = counts[k],*test(g)
        assert data == [(10,539,1,546,26348,58426,8738,31,0),
                        (8,539,1,544,26032,54013,8688,7,0)][k]
        print(k,*data)
    if full:
        seen = []
        original = pockets.seven_rows

        def record(g):
            seen.append(tuple(g))
            return original(g)

        pockets.seven_rows = record
        pockets.main()
        assert Counter(seen) == Counter(graphs)
        print('raw pocket multiset matched',len(seen))


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:] not in ([],['--full']):
        raise SystemExit('usage: python3 -IB pockets109.py [--full]')
    main(bool(sys.argv[1:]))
