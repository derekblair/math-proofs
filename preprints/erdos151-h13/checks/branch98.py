"""Check the final-spoke test on a bounded sample of both 25/68 streams.

Use the directory of the two filtered streams from the first 128 inputs
in priority96.py. Hold back a largest spoke of one minimizing root, and
try every independent replacement of that length. The counts refer to
labelled trials and allow repeats across different prefixes.
"""
from collections import Counter
from itertools import islice
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from floor_extensions import vertices

FULL = (1 << 25) - 1
SAMPLE = 1024
COLUMNS = ('rows', 'pair', 'weight', 'masks', 'contacts', 'propagation', 'all sevens',
           'negative slack', 'forbidden core vertices', 'forced core vertices', 'fixed rows')
EXPECTED = {
    (6, 34): (489736, 7154, 5765, 2726, 1365, 1235, 1211, 1, 7303, 4577, 795),
    (5, 39): (574661, 5107, 5088, 4653, 2577, 2510, 1993, 6, 1879, 1340, 214),
}


def independent(g, pool, size):
    if size == 0:
        yield 0
        return
    while pool.bit_count() >= size:
        bit = pool & -pool
        pool ^= bit
        for tail in independent(g, pool & ~g[bit.bit_length() - 1], size - 1):
            yield bit | tail


def stats(g):
    d = [s.bit_count() for s in g]
    return d, [sum(d[x] for x in vertices(s)) for s in g]


def assigned(g, D, c):
    # Direct reference test via the minimum and all minimizing degrees.
    d, s = stats(g)
    z = [2*(68-u + a*a - 5*a) for a, u in zip(d, s)]
    least = min(z)
    ties = [x for x in range(25) if z[x] == least]
    return (least == 2*(c + D*D - 5*D)
            and min(d[x] for x in ties) >= 5 and max(d[x] for x in ties) == D)


def trial(g, D, c, b, counts):
    assert len(g) == 25 and all(0 <= m <= FULL for m in g)
    for i, m in enumerate(g):
        for j in vertices(m):
            assert g[j] >> i & 1 and not m & g[j]
    d, s = stats(g)
    assert sum(d) == 136 and max(d) in (6, 7)
    assert assigned(g, D, c)
    v = next(i for i in range(25) if d[i] == D and s[i] == 68-c)
    w = max(vertices(g[v]), key=d.__getitem__)
    k = d[w]
    assert k in (6, 7)
    counts['degree', k] += 1
    Q = FULL ^ (1 << v) ^ g[v]
    T = FULL ^ (1 << w)
    partial = [m & T if i != w else 0 for i, m in enumerate(g)]
    a, u = stats(partial)

    def quota(x):
        return b + x*x + int(5 <= x <= D) - 5*x

    must = forbidden = 0
    contacts = []
    for x in vertices(T):
        slack = quota(a[x]) - u[x]
        if slack < 0:
            must |= 1 << x
            assert a[x] == 6 and -slack <= 13-D-k
        if u[x]+k > quota(a[x]+1):
            forbidden |= 1 << x
        if slack <= 0:
            forbidden |= partial[x]
        elif slack < min(a[x], k):
            contacts.append((partial[x], slack))
    counts['negative slack'] += must.bit_count()
    counts['forbidden core vertices'] += (forbidden & Q).bit_count()

    # With the last row inserted, no two spokes can miss a six in Q.
    tests = [m for m in independent(g, Q, 6)
             if any(not m & g[i] for i in vertices(g[v] & T))]
    assert not any(independent(g, T, 8))
    sevens = list(independent(g, T, 7))
    # Maintain forced <= R <= live. The root is in R. Its neighbors
    # cannot be. Every seven in T must keep at least one contact in R.
    forced = must | (1 << v)
    live = T & ~forbidden
    while True:
        old = forced, live
        for x in vertices(forced):
            live &= ~partial[x]
        for neighbors, capacity in contacts:
            if (neighbors & forced).bit_count() == capacity:
                live &= ~neighbors | forced
        for seven in sevens:
            possible = seven & live
            assert possible
            if possible.bit_count() == 1:
                forced |= possible
        if forced.bit_count() == k:
            live = forced
        if live.bit_count() == k:
            forced = live
        assert not forced & ~g[w] and not g[w] & ~live
        if old == (forced, live):
            break
    counts['forced core vertices'] += (forced & Q).bit_count()
    counts['fixed rows'] += forced == live
    original = False
    for rest in independent(g, Q, k-1):
        counts['rows'] += 1
        if any(not m & rest for m in tests):
            continue
        counts['pair'] += 1
        R = rest | (1 << v)
        weight = k + sum(a[y] for y in vertices(R))
        score = weight <= quota(k)
        if score:
            counts['weight'] += 1
            score = not must & ~R and not forbidden & R
            if score:
                counts['masks'] += 1
                score = all((m & R).bit_count() <= t for m, t in contacts)
                if score:
                    counts['contacts'] += 1
        check = partial.copy()
        check[w] = R
        for y in vertices(R):
            check[y] |= 1 << w
        assert score == assigned(check, D, c)
        passed = score and all(m & R for m in sevens)
        reduced = not forced & ~R and not R & ~live
        if score and reduced:
            counts['propagation'] += 1
        if passed:
            assert reduced
            counts['all sevens'] += 1
        if R == g[w]:
            assert passed and check == g
            original = True
    assert original


def main(folder):
    for D, c, b in [(6, 34, 27), (5, 39, 28)]:
        stem = f'{24-D}{c}-pre.filtered'
        counts = Counter()
        with (folder / stem).open() as f:
            for row in islice(f, SAMPLE):
                trial(list(map(int, row.split())), D, c, b, counts)
        assert counts['degree', 6] + counts['degree', 7] == SAMPLE
        assert tuple(counts[name] for name in COLUMNS) == EXPECTED[D, c]
        print(stem, 'degrees 6 and 7', counts['degree', 6], counts['degree', 7])
        print({name: counts[name] for name in COLUMNS}, flush=True)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit(__doc__)
    main(Path(sys.argv[1]))
