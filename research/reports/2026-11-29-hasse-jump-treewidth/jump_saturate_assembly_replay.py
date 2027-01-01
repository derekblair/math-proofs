"""Combine certificates and saturated searches on separate component quotients.

Check the resulting named tapes on the original vertices. Compare the peak
number of rows actually enumerated with the cost formula and the bound in
terms of the largest remaining quotient.
"""

from collections import Counter
from functools import cache
from itertools import permutations
from random import Random

from jump_assembly_replay import groups, least, target
from jump_band_replay import layered, sweep
from jump_expression_search_replay import interpret
from jump_forest_palette_replay import rebuild
from jump_profiles_replay import covers, inflate, orders, quotient, rename, shortest
from jump_saturate_palette_replay import rules, step
from jump_two_replay import allowed, assemble, induced, path, read


@cache
def search(n, graph, d):
    """Count the rows at each palette including zero and the winner."""
    seen = []
    horizon = n*n + 3*n + 1
    for k in range(n+2):
        table = rules(n, k, graph)
        seen.append(len(table))
        bank = {}
        for _ in range(horizon):
            new = step(n, k, table, bank, horizon*(1+k*k))
            if new == bank:
                break
            bank = new
        final = [bank[c] for c in table if c in bank and -1 not in c]
        if final:
            tape = min(final, key=len)
            read(tape, n, k, d, graph)
            assert max(seen) == (k+1)**n
            return k, tape, max(seen)
    raise AssertionError('No winner')


def solve(n, order, d, stats):
    labels, roots, edges, reduced = quotient(n, order, Counter())
    r = len(roots)
    # Every part here is either empty or connected. Two's maximum
    # component quotient size therefore equals r.
    small = allowed(n, r, 4, 0)
    if small:
        blocks = [(g, quotient(len(g), induced(g, order), Counter())) for g in groups(n, edges)]
        k, tape = assemble(blocks, d)
    else:
        band, raw, _ = sweep(r, reduced)
        k, tape = band+2, inflate(labels, raw)
    read(tape, n, k, d, target(edges, d))
    forest = rebuild(r, reduced, Counter())
    ready = small or k <= 3 or forest is not None
    request = 0 if ready else r
    graph = frozenset() if ready else target(reduced, d)
    winner, raw, rows = search(request, graph, d)
    if k <= 3:
        branch = 'small' if small else 'band'
    elif forest is not None:
        branch = 'forest'
        k, tape = 3, inflate(labels, forest)
    elif small:
        branch = 'small'
    else:
        branch = 'saturated'
        k, tape = winner, inflate(labels, raw)
        assert len(tape) == len(raw)+2*(n-r)
        stats['expanded search'] += n > r
    assert rows == (1 if ready else (k+1)**r)
    read(tape, n, k, d, target(edges, d))
    if r <= 5:
        assert k == least(r, d, target(reduced, d))[0]
        stats['quotient minima'] += 1
    else:
        # These larger controls admit three colours and contain a P4.
        # Restriction to that path rules out the two smaller palettes.
        four = path(r, reduced)
        assert four is not None and k == 3
        assert shortest(4, 2, d, target(induced(four, reduced), d)) is None
        stats['path lower bounds'] += 1
    return k, tape, r, request, rows, branch


def check(n, order, stats):
    edges = covers(n, order)
    parts = groups(n, edges)
    stats['orders'] += 1
    stats['largest'] = max(n, stats['largest'])
    results = []
    for d in (False, True):
        tape, palette, branches = [], 1, set()
        peak = residual = demand = 0
        for i, names in enumerate(parts):
            assert not names or i == max(names)
            k, local, r, request, rows, branch = solve(
                len(names), induced(names, order), d, stats)
            if names:
                branches.add(branch)
                stats[branch] += 1
            else:
                stats['absent'] += 1
            moved = [(op, colour, names[j] if op == 1 else j) for op, colour, j in local]
            c, g = interpret(moved, n, k, d)
            assert [x for x in range(n) if c[x] >= 0] == names
            assert g == target(frozenset((x, y) for x, y in edges if x in names), d)
            tape.extend(moved)
            palette = max(palette, k)
            peak = max(peak, rows)
            demand = max(demand, (k+1)**r)
            residual = max(residual, request)
        tape.append((0, 0, 0))
        tape.extend([(2, 0, 0)]*n)
        read(tape, n, palette, d, target(edges, d))
        if n <= 5:
            assert palette == least(n, d, target(edges, d))[0]
            stats['whole minima'] += 1
        assert peak <= demand
        assert peak <= (residual+2)**residual
        assert peak+n+1 <= ((residual+2)**residual+1)*(n+1)
        assert (peak <= 1) == (residual == 0)
        stats['mixed'] += len(branches) > 1 and 'saturated' in branches
        stats['strict savings'] += peak < demand
        stats['readings'] += 1
        stats['maximum peak'] = max(stats['maximum peak'], peak)
        results.append((palette, peak, residual))
    return tuple(results)


def bundle(parts, rng=None):
    n, order = 0, set()
    for size, rel in parts:
        order.update((x+n, y+n) for x, y in rel)
        n += size
    p = list(range(n))
    if rng is not None:
        rng.shuffle(p)
    return n, rename(order, p)


def controls(stats):
    rng = Random(19678)
    pentagon = frozenset({(0, 1), (1, 2), (0, 2), (3, 2), (3, 4), (0, 4)})
    cloned = frozenset((3*x+i, 3*y+j) for x, y in pentagon for i in range(3) for j in range(3))
    isolated = (8, frozenset())
    chain = (24, layered([0, *range(2, 24), 1]))
    ordered = (10, layered(range(10)))
    copied = (20, layered([0, *range(2, 10), 1]*2))
    easy = [isolated, chain, ordered, copied, (3, layered(range(3)))]
    hard = [(5, pentagon), (15, cloned)]
    assert check(0, frozenset(), stats) == ((1, 0, 0),)*2
    assert check(*isolated, stats) == ((1, 1, 0),)*2
    for parts in ([chain], [copied], easy):
        assert check(*bundle(parts), stats) == ((3, 1, 0),)*2
    for parts in ([hard[0]], [hard[1]], hard, easy+hard):
        for shuffle in (None, rng):
            assert check(*bundle(parts, shuffle), stats) == ((3, 4**5, 5),)*2
    # A second unresolved quotient is larger by one. The maximum
    # comes from this component even alongside a much longer chain.
    pendant = (6, pentagon | {(3, 5)})
    assert check(*bundle(easy+hard+[pendant]), stats) == ((3, 4**6, 6),)*2
    assert stats['mixed'] and stats['expanded search'] and stats['strict savings']
    assert all(stats[b] for b in ('small', 'band', 'forest', 'saturated'))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    small = Counter()
    for size in range(5):
        for rel in {rename(a, p) for a in orders(size) for p in permutations(range(size))}:
            check(size, rel, small)
    assert small['orders'] == 243 and small['whole minima'] == 486
    print('labelled', dict(sorted(small.items())))
    other = Counter()
    controls(other)
    print('controls', dict(sorted(other.items())))
