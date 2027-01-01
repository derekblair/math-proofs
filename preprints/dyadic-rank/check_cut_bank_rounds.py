"""Run with python3 -B. Check addressed cuts in postorder across odd primes.

Use the same routed panels and dirty storage throughout each host. Only
the component checks test charges. The host comparison tests values.
"""
from collections import Counter
from random import Random
from unittest.mock import patch

import check_cut_bank_scan as packed
from check_cut_build import numeral, strip
from check_cut_head_bank import Bank
from check_cut_odd import screen
from check_cut_panel_words import fetch, route
from check_cut_pivot import depth, rank
from check_cut_stream import checked
from check_cut_word_pivot import Words, replay


def postorder(vs, h):
    if h:
        mid = len(vs)//2
        l, u = vs[:mid], vs[mid:]
        yield from postorder(l, h-1)
        yield from postorder(u, h-1)
        yield l, u
        yield u, l


def panel(directory, s, t, n, banks):
    h, w = depth(n), banks.word

    def batch(ids):
        assert len(ids) <= banks.limit
        return banks.batch(n, [fetch(directory, x, h)[0] for x in ids])

    def merge(ids, d):
        if d:
            mid = len(ids)//2
            ids = merge(ids[:mid], d-1) + merge(ids[mid:], d-1)
        return sorted(ids[i] for i, _, _ in batch(ids))

    names = merge(sorted(s), depth(len(s)))
    tape = batch(names)
    assert len(tape) == len(names)
    # Interpolate from the separate membership interface of the directory.
    rows = {x: {y for y in t if fetch(fetch(directory, x, h)[1], y, h)} for x in s}
    basis = [rows[x] for x in names]
    coeff = {x: replay(rows[x], basis, tape, w) for x in s}
    return [({x: coeff[x][i] for x in s}, {y: int(y in row) for y in t})
            for i, row in enumerate(basis)]


def host(raw, order, rng, stats):
    n, e = len(raw), sum(map(len, raw))
    adj = list(map(set, raw))
    panels = route(raw, order, Counter())
    cuts = list(postorder(order, depth(n)))
    assert len(cuts) == len(panels) == 2*(2**depth(n)-1)
    r = max([1]+[rank([adj[x] for x in s], t) for s, t in cuts])
    qs, b, _ = screen(3)
    heads = Bank(n, (n+e)*n.bit_length(), rng)
    banks = packed.Coupled(qs[0], b, 3, 5, 2*r, 7, Counter())
    counts, roots = Counter(), {}

    def addressed(size, rows, ledger):
        assert size == n
        events = heads.check(0, rows, counts)
        assert events == list(checked(n, rows, ledger))
        return events

    with patch.object(packed, 'checked', addressed):
        for q in qs:
            banks.word = Words(q, b)
            seen, widths = {}, []
            for s, t in cuts:
                terms = panel(panels[tuple(s), tuple(t)], s, t, n, banks)
                rational, ref = strip(adj, s, t, q, b, Counter())
                assert [({x: numeral(b, l[x]) for x in s}, {y: numeral(b, u[y]) for y in t})
                        for l, u in terms] == ref
                widths.append(len(terms))
                stats.update(panels=1, empty=not terms, drops=len(terms) < rational)
                for x in s:
                    for y in t:
                        assert (x, y) not in seen
                        seen[x, y] = sum(l[x]*u[y] for l, u in terms) % q
            assert seen == {(x, y): int(y in raw[x]) for x in order for y in order if x != y}
            roots[q] = widths[-2:]
            stats.update(rounds=1, entries=len(seen))
    assert counts['batches'] == banks.stats['batches']
    stats.update(hosts=1, batches=counts['batches'], packets=counts['packets'],
                 pivots=banks.stats['pivots'], misses=banks.stats['misses'])
    return roots


def main():
    stats, rng = Counter(), Random(182502)
    # Both root blocks are J-I, in reversed order with repeated raw entries.
    raw = [[y for y in reversed(range(8)) if x % 4 != y % 4] for x in range(8)]
    roots = host([row+row[:2] for row in raw], list(range(8)), rng, stats)
    assert roots == {3: [3, 3], 5: [4, 4], 7: [4, 4]}
    for n in (0, 1, 2, 3, 5, 8, 11):
        for density in (0, 30, 70, 100):
            raw = [[y for y in range(n) if x != y and rng.randrange(100) < density]
                   for x in range(n)]
            for row in raw:
                row.extend(row[::3])
                rng.shuffle(row)
            host(raw, rng.sample(range(n), n), rng, stats)
    assert stats['packets'] == stats['pivots']+stats['misses']
    assert all(stats[k] for k in ('empty', 'drops', 'misses', 'pivots'))
    print(' '.join(f'{k}={stats[k]}' for k in sorted(stats)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
