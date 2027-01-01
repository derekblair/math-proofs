"""Reverse controls at 25/69. Enumerate maximal rows, including repeated
rows, then verify inclusions by explicit permutations. This is not forward
coverage. Use --emit to write the Lean table definition to stdout.
"""
from collections import Counter
from itertools import combinations
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from enclosed113 import BASE, critical, envelope, canonical_order, valid, independent_sets
from floor_extensions import vertices
from seven66 import avoiding, maximal, pack
from tight_chain import build


def choices(tags):
    # A zero signature can repeat. Three occurrences miss a common six:
    # outside one row are at least 18 vertices, or check this directly below.
    ids = [i for i,t in enumerate(tags) if t]
    zeros = [i for i,t in enumerate(tags) if not t]
    assert len(zeros) <= 1
    for k in range(3 if zeros else 1):
        for hit in pack([tags[i] for i in ids], 8-k):
            yield tuple(zeros*k + [ids[i] for i in hit])


def roots(g, e):
    return [i for i,r in enumerate(g) if r.bit_count() == 8 and
            sum(g[x].bit_count() for x in vertices(r)) == e-69]


def eligible(g, e):
    return (len(roots(g,e)) >= (4 if e == 132 else 12) and
            all(e-sum(g[x].bit_count() for x in vertices(r)) >= 69
                for r in g if r.bit_count() == 8))


def cuts():
    lo = [i for i,m in enumerate(BASE) if m.bit_count() == 7]
    edits = [(i,j) for i,j in combinations(lo,2) if not BASE[i] >> j & 1 and not BASE[i] & BASE[j]]
    assert len(edits) == 13 and valid(BASE,8,129)
    tables, models = set(), set()
    for count in (2,3):
        e = 129+count
        n = k = d = 0
        for extra in combinations(edits,count):
            if len({x for edge in extra for x in edge}) != 2*count:
                continue
            g = list(BASE)
            for i,j in extra:
                g[i] |= 1 << j
                g[j] |= 1 << i
            n += 1
            if not eligible(g,e):
                continue
            k += 1
            models.add(canonical_order(g)[0])
            for i in roots(g,e):
                left = [j for j in range(34) if j != i and not g[i] >> j & 1]
                cg = tuple(sum((g[x] >> y & 1) << l for l,y in enumerate(left)) for x in left)
                tables.add(canonical_order(cg)[0])
                d += 1
        print('edges, matchings, retained, models, roots, tables',e,n,k,len(models),d,len(tables),
              file=sys.stderr)
        assert (n,k,len(models),len(tables)) == ((66,0,0,0) if e==131 else (166,14,6,19))
    return models, sorted(tables)


def run():
    models,tables = cuts()
    counts = Counter()
    recovered, reached = set(), set()
    reference,bo = canonical_order(BASE)
    images = {}
    upper = envelope()
    for num,table in enumerate(tables):
        assert valid(table,7,69)
        sets = independent_sets(table,7)
        masks = sorted(m for group in sets for m in group if maximal(table,m))
        tags = list(avoiding(masks,sets[7],25))
        assert all(t or any(not m & a for a in sets[6]) for t,m in zip(tags,masks,strict=True))
        counts['zero'] += tags.count(0)
        for ids in choices(tags):
            rows = tuple(masks[i] for i in ids)
            s = sum(x.bit_count() for x in rows)
            counts['pack',s] += 1
            # The pair test handles sevens. Try sixes first.
            if s < 54 or any(k+sum(not r&m for r in rows)>8
                             for k in range(6,-1,-1) for m in sets[k]):
                continue
            counts['pass',s] += 1
            g = build(table,rows)
            assert s == 56 and valid(g,8,133)
            key,order = canonical_order(critical(g))
            assert key == reference
            image = dict(zip(bo,order,strict=True))
            p = tuple(image[i] for i in range(34))
            assert sorted(p) == list(range(34))
            numbered = tuple(sum((g[x] >> y & 1) << i for i,y in enumerate(p)) for x in p)
            assert all(BASE[i] & ~m == m & ~upper[i] == 0 for i,m in enumerate(numbered))
            images[canonical_order(g)[0]] = numbered
            # Recover the 132-edge inputs by undoing a single cross edge.
            for i in range(25,33):
                for j in vertices(g[i] & ((1<<25)-1)):
                    if not nine_free(g,i,j):
                        continue
                    h = list(g)
                    h[i] ^= 1 << j
                    h[j] ^= 1 << i
                    if eligible(h,132):
                        reached.add(num)
                        recovered.add(canonical_order(h)[0])
        print(num,len(masks),tags.count(0),counts['pack',55],counts['pack',56],counts['pass',56],
              len(images),file=sys.stderr,flush=True)
    assert counts == {'zero':2,('pack',56):35051,('pack',55):330,('pass',56):57}
    assert len(images) == 30 and reached == set(range(19)) and recovered == models
    print('all 19 controls and six input models recovered',file=sys.stderr)
    return 'def thirty : List (List ℕ) :=\n  [' + ',\n   '.join(
        str(list(images[k])) for k in sorted(images)) + ']'


def nine_free(g,i,j):
    # Only the four non-base edges can be removed in a valid restoration.
    from envelope113 import nine
    return nine(g,i,j) is None


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:] not in ([],['--emit']):
        raise SystemExit('usage: python3 -IB root69_114.py [--emit]')
    data = run()
    if sys.argv[1:]:
        print(data)
    else:
        path = Path(__file__).resolve().parents[3]/'lean/MathProofs/Erdos151/RamseyThirty114.lean'
        assert data in path.read_text()
        print('30 tables match Lean',sha256(data.encode()).hexdigest())
