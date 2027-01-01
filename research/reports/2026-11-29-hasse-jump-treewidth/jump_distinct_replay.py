"""Finite tests for the size-only width, distinct calls and address plan.

Enumerate all matrices with mandatory private edges through three pairs.
Independently count the optimal extensions and test KnownPairs. The
larger test uses lifted orders and a second valid deletion certificate.
"""
from collections import Counter
from itertools import permutations, product
from math import factorial

from jump_bank_mail_replay import measure, order, questions


def width(n):
    assert n % 2 == 0
    k = n // 2
    w = factorial(k).bit_length()
    assert 1 <= w <= k.bit_length()*k + 1 <= n*n + 1
    return w


def promised(stats):
    for k in range(4):
        n = 2*k
        private = {(i, i+1) for i in range(0, n, 2)}
        optional = sorted(set(product(range(0, n, 2), range(1, n, 2))) - private)
        top = 0
        for mask in product((False, True), repeat=len(optional)):
            arcs = private | {a for a, bit in zip(optional, mask) if bit}
            best = -1
            winners = []
            for p in permutations(range(n)):
                if any(p.index(i) >= p.index(j) for i, j in arcs):
                    continue
                score = sum(a in arcs for a in zip(p, p[1:]))
                if score > best:
                    winners.clear()
                    best = score
                if score == best:
                    winners.append(p)
            known = all(p.index(i)+1 == p.index(j) for p in winners for i, j in private)
            stats['private matrices'] += 1
            if not known:
                stats['rejected'] += 1
                continue
            blocks = {tuple(p[i]//2 for i in range(0, n, 2)) for p in winners}
            assert len(blocks) == len(winners) <= factorial(k)
            assert all(tuple(2*v+b for v in r for b in (0, 1)) in winners for r in blocks)
            top = max(top, len(winners))
            assert best == k
            # Removing the even vertices leaves no edges. At equality no
            # deletion is needed since only the private edges remain.
            deleted = [] if not any(mask) else list(range(0, n, 2))
            y = order(n, arcs), (deleted, max(n-1-best, 0))
            yield y, len(winners)
        assert top == factorial(k) and top.bit_length() == width(n)


def bank(xs, keys):
    """Keep the last representative per key, in occurrence order."""
    seen = set()
    retained = []
    for y, i in reversed(xs):
        if i >= width(y[0][0]):
            continue
        key = keys[id(y)], i
        if key not in seen:
            retained.append((y, i))
            seen.add(key)
    return retained[::-1]


class Reply:
    def __init__(self, data, limit):
        self.data = data
        self.limit = limit

    def __len__(self):
        raise AssertionError('Supplied replies have no length budget')

    def __getitem__(self, i):
        assert 0 <= i < self.limit
        try:
            return self.data[i]
        except IndexError:
            return False


def restricted(pool, stats):
    no, value = next((y, c) for y, c in pool if y[0][0] == 4 and not y[1][0])
    assert value == 2 and value % 2 == 0
    for y, count in pool:
        n = y[0][0]
        for i in [0, width(n)-1, width(n), n*n+1, 1 << 4096]:
            j = min(i, n*n+1)
            if j < width(n):
                z, a = (y, j), count
            else:
                z, a = (no, 0), value
                stats['fixed no'] += 1
            size = z[0][0][0]
            assert z[1] < width(size) and size <= 4*(n+i.bit_length()+1)
            assert len(z[0][1][0]) <= len(y[1][0])
            assert measure(z)[0] <= 16*(size+1)**2
            assert (count >> i) & 1 == (a >> z[1]) & 1
            stats['restricted tests'] += 1


def replay(rows, stats, full):
    keys = {}
    entries = {}
    sizes = {}
    xs = []
    for j, (y, value) in enumerate(rows):
        (n, matrix), (deleted, jumps) = y
        assert jumps == max(n//2-1, 0)
        d = n, tuple(map(tuple, matrix))
        keys[id(y)] = d
        assert entries.setdefault(d, value) == value
        sizes[id(y)] = measure(y)[0]
        assert 0 < value <= factorial(n//2)
        if full:
            positions = range(n*n+1)
        else:
            positions = (width(n), 1 << 4096, j % 7, width(n)-1, 0, j % 7)
        xs.extend((y, i) for i in positions)
    clipped = [(y, min(i, y[0][0]**2+1)) for y, i in xs]
    kept = bank(xs, keys)
    assert kept == bank(clipped, keys)
    index = {(keys[id(y)], i): j+1 for j, (y, i) in enumerate(kept)}
    assert len(index) == len(kept)
    last = {(keys[id(y)], i): j for j, (y, i) in enumerate(xs) if i < width(y[0][0])}
    assert list(index) == sorted(last, key=last.get)
    assert all(y is xs[last[keys[id(y)], i]][0] for y, i in kept)
    if full:
        assert set(index) == {(d, i) for d in entries for i in range(width(d[0]))}
        assert len(kept) == sum(width(n) for n, matrix in entries)
    charge = 1 + sum(sizes[id(y)]+i+3 for y, i in kept)
    assert charge == measure(kept)[0]
    assert charge <= 1 + sum(width(n)*16*(n+1)**2 for n, matrix in entries)
    assert charge <= 1 + sum(sizes[id(y)]+i+3 for y, i in clipped)
    plan = [index.get((keys[id(y)], i), 0) for y, i in clipped]
    assert measure(plan)[0] <= len(xs)*(len(kept)+2)+1
    genuine = [bool((entries[keys[id(y)]] >> i) & 1) for y, i in kept]
    for tape in (genuine, [], genuine[:-1], genuine+[True]*1024, [not x for x in genuine]):
        bits = Reply(tape, len(kept))
        out = [bits[i-1] if i else False for i in plan]
        padded = (tape + [False]*len(kept))[:len(kept)]
        expected = dict(zip(index, padded, strict=True))
        assert out == [expected.get((keys[id(y)], i), False) for y, i in xs]
        if padded == genuine:
            assert out == [bool((entries[keys[id(y)]] >> i) & 1) for y, i in xs]
        stats['restored cells'] += len(out)
        stats['tapes'] += 1
    stats['batches'] += 1
    stats['old calls'] += len(xs)
    stats['retained'] += len(kept)
    stats['written units'] += charge
    stats['sentinels'] += plan.count(0)
    stats['duplicates'] += len(xs) - plan.count(0) - len(kept)


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    stats = Counter()
    small = list(promised(stats))
    lifts = [item for k in range(6) for item in questions(k)]
    assert len(small) == 30 and len(lifts) == 408
    # Deleting the entire ground set is a valid alternative certificate.
    alt = [((d, (list(reversed(range(d[0]))), j)), a) for (d, (_, j)), a in lifts]
    restricted(lifts+small+alt, stats)
    for rows in [[], small, lifts, lifts+alt[::-1]+small]:
        replay(rows, stats, True)
        replay(rows, stats, False)
    for n in range(513):
        width(2*n)
    assert stats['duplicates'] > 0 and stats['sentinels'] > 0
    print(len(small), 'promised matrices,', len(lifts), 'lifts, 513 widths')
    print(dict(sorted(stats.items())))


if __name__ == '__main__':
    main()
