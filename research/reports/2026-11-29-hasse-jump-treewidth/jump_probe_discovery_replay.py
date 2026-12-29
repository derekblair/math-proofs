"""Discover a vertex permutation and a binary layout with exterior probes.

The generator takes only undirected adjacency rows. Its terminal batches
enumerate subsets in ascending integer mask order and keep the first
minimum. Tests compute an independent lower bound on the minimum palette
after discovery and interpret both orientations of the resulting layout.
"""

from collections import Counter
from itertools import permutations
from random import Random

from jump_cut_palette_replay import (clean, compile_tape, covers, interpret, orders,
                                     partition, rename, target)
from jump_terminal_cut_replay import exterior_basis, minimum_cut


def _check_probes(rows, region, probes):
    assert not probes & region
    seen = {}
    for i, row in enumerate(rows):
        if region & (1 << i):
            assert seen.setdefault(row & probes, row & ~region) == row & ~region
    assert len(seen) <= 1 << probes.bit_count()


def _balanced(rows, probes, stats):
    t = probes.bit_count()
    assert t >= 2
    winner, best = None, len(rows)+1
    w = 0
    for _ in range(1 << t):
        stats['candidates'] += 1
        if 3*max(w.bit_count(), t-w.bit_count()) <= 2*t:
            cut, rank = minimum_cut(rows, w, probes ^ w)
            assert cut & probes == w
            stats['calls'] += 1
            if rank < best:
                winner, best = cut, rank
        w = (w-probes) & probes
    assert winner is not None and w == 0
    stats['max winning rank'] = max(stats['max winning rank'], best)
    return winner, best


def discover(rows, stats=None):
    """Return the leaf order and a map from parent masks to child masks."""
    if stats is None:
        stats = Counter()
    full = (1 << len(rows))-1
    pending = [(full, 0)]
    leaves, split = [], {}
    while pending:
        s, t = pending.pop()
        _check_probes(rows, s, t)
        stats['nodes'] += 1
        stats['max probes'] = max(stats['max probes'], t.bit_count())
        if s.bit_count() <= 1:
            if s:
                leaves.append(s.bit_length()-1)
            continue
        v = s & -s
        if t.bit_count() <= 1:
            left, right = (v, 0), (s ^ v, t | v)
            stats['small peels'] += 1
        else:
            cut, rank = _balanced(rows, t, stats)

            def child(side):
                basis = exterior_basis(rows, side)
                assert basis.bit_count() == rank
                _check_probes(rows, side, basis)
                probes = (t & side) | basis
                assert probes.bit_count() <= (2*t.bit_count())//3 + rank
                _check_probes(rows, s & side, probes)
                return s & side, probes

            left, right = child(cut), child(full ^ cut)
            if left[0] and right[0]:
                stats['genuine splits'] += 1
            else:
                # Use the refreshed probes on the whole region, then peel.
                refreshed = left[1] if left[0] else right[1]
                left, right = (v, 0), (s ^ v, refreshed | v)
                stats['nonseparating peels'] += 1
                stats['strict refreshes'] += refreshed.bit_count() < t.bit_count()
        a, b = left[0], right[0]
        assert a and b and not a & b and a | b == s and s not in split
        split[s] = a, b
        pending.extend((right, left))
    assert len(split) == max(0, len(rows)-1)
    return leaves, split


def _read(n, arcs, order, split, k, stats):
    """Check contiguous supports and compile using only the 2n-1 visited nodes."""
    full = (1 << n)-1
    assert sorted(order) == list(range(n))
    masks = [1 << x for x in order] + list(reversed(split))
    assert not masks or masks[-1] == full
    index = {mask: i for i, mask in enumerate(masks, 1)}
    forks = {index[s]: (index[a], index[b]) for s, (a, b) in split.items()}
    out, inc = [0]*n, [0]*n
    for i, j in arcs:
        out[i] |= 1 << j
        inc[j] |= 1 << i
    banks = [[()], [()]]
    for s in masks:
        positions = [i for i, x in enumerate(order) if s & (1 << x)]
        assert positions[-1]-positions[0]+1 == len(positions) == s.bit_count()
        undirected, directed, bits = {}, {}, {}
        for x in range(n):
            if s & (1 << x):
                a, b = out[x] & ~s, inc[x] & ~s
                undirected.setdefault(a | b, []).append(x)
                directed.setdefault((a, b), []).append(x)
                assert bits.setdefault((a | b, bool(a)), (a, b)) == (a, b)
        assert len(undirected) <= len(directed) <= 2*len(undirected)
        stats['orientation refinements'] += len(undirected) < len(directed)
        for bank, classes in zip(banks, (undirected, directed)):
            bank.append(tuple(classes.values()))
    charges = []
    for mode, bank in enumerate(banks):
        charge = max((len(bank[a])+len(bank[b]) for a, b in forks.values()), default=1)
        assert charge <= (2 << mode)*(1 << (3*k+1))
        charges.append(charge)
        graph = target(arcs, bool(mode))
        tape = compile_tape(bank, forks, charge, graph, bool(mode), stats)
        assert clean(tape)
        assert [x for op, _, x in tape if op == 1] == order
        assert interpret(tape, n, charge, bool(mode)) == ((0,)*n, graph)
        stats['tapes'] += 1
        stats['instructions'] += len(tape)
    assert charges[0] <= charges[1] <= 2*charges[0]
    stats['max undirected charge'] = max(stats['max undirected charge'], charges[0])
    stats['max directed charge'] = max(stats['max directed charge'], charges[1])
    return charges


def check(n, arcs, stats, matching=False):
    rows = [0]*n
    for i, j in arcs:
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    local = Counter()
    order, split = discover(rows, local)
    # A nonempty matching has optimal peak load one: join the two leaves
    # of each pair first, then combine unions of whole pairs.
    k = 1 if matching else partition(n, target(arcs, False))[1]
    assert local['max winning rank'] <= k and local['max probes'] <= 3*k+1
    assert local['nodes'] == max(1, 2*n-1)
    assert local['calls'] <= local['candidates'] <= max(0, n-1)*(1 << (3*k+1))
    for key, value in local.items():
        if key.startswith('max '):
            stats[key] = max(stats[key], value)
        else:
            stats[key] += value
    stats['changed orders'] += order != list(range(n))
    stats['orders'] += 1
    stats['max vertices'] = max(stats['max vertices'], n)
    return _read(n, arcs, order, split, k, stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    counts = Counter()
    for n in range(6):
        labelled = {rename(rel, p) for rel in orders(n) for p in permutations(range(n))}
        for rel in labelled:
            check(n, covers(n, rel), counts)
    assert counts['orders'] == 4474 and counts['tapes'] == 8948
    assert counts['genuine splits'] and counts['nonseparating peels']
    assert counts['orientation refinements'] and counts['changed orders']
    print('all labelled orders through five vertices', dict(sorted(counts.items())))

    counts = Counter()
    rng = Random(80196)
    for n in range(6, 13):
        for _ in range(12):
            # Transitive closure of a random forward relation.
            rel = {(x, y) for x in range(n) for y in range(x+1, n) if rng.randrange(3) == 0}
            for y in range(n):
                rel |= {(x, z) for x, v in rel for u, z in rel if v == y == u}
            check(n, rename(covers(n, rel), rng.sample(range(n), n)), counts)
    assert counts['strict refreshes'] and counts['max winning rank'] >= 2
    print('seeded relabellings through twelve vertices', dict(sorted(counts.items())))

    counts = Counter()
    for m in (*range(1, 13), 16, 32, 64):
        arcs = frozenset((i, i+m) for i in range(m))
        charge = check(2*m, arcs, counts, matching=True)
        assert max(charge) <= 4
        if m == 64:
            print('64 pairs, input interval optimum', m+1, 'discovered charges', charge)
    print('matchings', dict(sorted(counts.items())))
