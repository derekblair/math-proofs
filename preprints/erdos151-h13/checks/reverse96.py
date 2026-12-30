"""Reverse the 25/68 search on the checked branches, retaining the root."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from branch96 import BRANCHES, SCORE76
from cover94 import BASE
from floor_extensions import canonical_order, vertices
from tight_chain import build


def roots(g):
    # Keep every minimum, including ties at different degrees.
    tests = []
    for row in g:
        d = row.bit_count()
        c = 68-sum(g[v].bit_count() for v in vertices(row))
        tests.append((2*c+2*d*d-10*d, (24-d, c)))
    best = min(tests)[0]
    return {pair for cost, pair in tests if cost == best}


def key(g, root):
    # Adjoin a pendant vertex. Its unique neighbor identifies the
    # original root even if the full graph has several 68-edge cuts.
    marked = list(g)+[1 << root]
    marked[root] |= 1 << 34
    assert min(v.bit_count() for v in g) > 1
    return canonical_order(marked)


def extensions():
    pairs = [(x, y) for x, y in combinations(range(34), 2)
             if BASE[x].bit_count() == BASE[y].bit_count() == 7
             and not BASE[x] >> y & 1 and not BASE[x] & BASE[y]]
    assert len(pairs) == 13
    counts = Counter()
    for k in range(1, 4):
        for edges in combinations(pairs, k):
            if len({v for edge in edges for v in edge}) != 2*k:
                continue
            g = list(BASE)
            for x, y in edges:
                g[x] |= 1 << y
                g[y] |= 1 << x
            counts[129+k] += 1
            yield 129+k, g
    assert counts == {130: 13, 131: 66, 132: 166}


def reference(selected=BRANCHES):
    result = defaultdict(dict)
    controls = Counter()
    for edges, g in extensions():
        for v, row in enumerate(g):
            if row.bit_count() != 8 or edges-sum(g[i].bit_count() for i in vertices(row)) != 68:
                continue
            keep = [i for i in range(34) if i != v and not row >> i & 1]
            cut = [sum((g[x] >> y & 1) << j for j, y in enumerate(keep)) for x in keep]
            assert len(cut) == 25 and sum(r.bit_count() for r in cut) == 136
            branches = roots(cut)
            if edges == 130:
                controls[tuple(sorted(branches))] += 1
            if branches.intersection(selected):
                code, order = key(g, v)
                for branch in branches.intersection(selected):
                    result[branch, edges][code] = (v, order)
    assert controls == {((18, 30),): 60, ((18, 31),): 30, ((18, 32),): 30}
    print('one-edge controls by minimum branch', sorted(controls.items()))
    return result


def critical(g):
    # Test all edges independently. A missed independent seven joins
    # the two endpoints to form a nine on deletion of the edge.
    def seven(pool, need):
        if need == 0:
            return True
        while pool.bit_count() >= need:
            bit = pool & -pool
            pool ^= bit
            if seven(pool & ~g[bit.bit_length()-1], need-1):
                return True
        return False

    for x, y in combinations(range(34), 2):
        if g[x] >> y & 1:
            assert seven(((1 << 34)-1) & ~g[x] & ~g[y], 7)
    low = sum(1 << i for i, row in enumerate(g) if row.bit_count() == 7)
    assert low.bit_count() == 8 and all(row.bit_count() in (7, 8) for row in g)
    return tuple(sorted((g[v] & low).bit_count() for v in vertices(low)))


def compare(directory, selected=BRANCHES):
    models = reference(selected)
    exceptions = {}
    for pair, (expected, final, copies, _) in selected.items():
        prefix = directory / ('%d%d' % pair)
        outputs = defaultdict(list)
        for line in prefix.with_suffix('.out').read_text().splitlines():
            i, *rows = map(int, line.split())
            outputs[i].append(rows)
        assert sum(map(len, outputs.values())) == final[-1]
        classes = defaultdict(set)
        other = defaultdict(set)
        counts = Counter()
        with prefix.with_suffix('.g').open() as stream:
            for i, line in enumerate(stream):
                if i not in outputs:
                    continue
                cut = tuple(map(int, line.split()))
                assert pair in roots(cut)
                for rows in outputs.pop(i):
                    g = build(cut, rows)
                    e = sum(r.bit_count() for r in g)//2
                    code, order = key(g, 33)
                    if code not in models[pair, e]:
                        assert e == 132
                        degrees = critical(g)
                        assert max(degrees) <= 2
                        exceptions[canonical_order(g)[0]] = degrees
                        other[i].add(code)
                        continue
                    root, perm = models[pair, e][code]
                    image = dict(zip(perm, order, strict=True))
                    assert image[34] == 34 and image[root] == 33
                    assert sorted(image.values()) == list(range(35))
                    assert all(g[image[x]] >> image[y] & 1 for x in range(34)
                               for y in vertices(BASE[x]))
                    counts[e] += 1
                    classes[e].add(code)
        assert i+1 == expected[-1] and not outputs and counts[130] == copies
        for e in range(130, 133):
            assert classes[e] == models[pair, e].keys()
        assert sum(counts.values())+sum(map(len, other.values())) == final[-1]
        print(pair, 'copies and rooted classes', [(counts[e], len(classes[e])) for e in range(130, 133)])
        print('critical at 132 by table', sorted((i, len(v)) for i, v in other.items()))
    print('critical graphs, degrees among sevens', len(exceptions), sorted(exceptions.values()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    if len(sys.argv) == 2:
        compare(Path(sys.argv[1]))
    elif len(sys.argv) == 3 and sys.argv[1] == '--score76':
        compare(Path(sys.argv[2]), SCORE76)
    else:
        raise SystemExit('usage: reverse96.py [--score76] DIRECTORY')
