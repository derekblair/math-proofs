"""Screen bounded offers on each prefix, with no supplied cut certificates.

Independently enumerate connected vertex sets with equal neighbourhoods
to check the ordered-pair weights. Only the screened lists drive recovery.
"""

from collections import Counter
from itertools import combinations
from random import Random

from jump_guide_build_replay import check
from jump_joint_replay import extensions, on_tape
from jump_profiles_replay import covers, orders, rename
from jump_select_guided_replay import offers, pieces
from jump_width_completion_replay import exact_width, measure
from jump_width_detour_replay import residual
from jump_width_holes_replay import adjacency, components, neighbourhood
from jump_width_inherit_replay import tape
from jump_width_profiles_replay import bits, subsets
from jump_width_select_replay import stream


def literal(adj, live):
    """Group connected sets by their external neighbours in the prefix."""
    buckets = {}
    for a in subsets(live, 0):
        root = a & -a
        if root and all(residual(adj, a, root, v) is not None for v in bits(a ^ root)):
            boundary = sum(v for v in bits(live ^ a) if adj[v] & a)
            buckets.setdefault(boundary, []).append(a)
    return {s: sum(1 for a in sides for b in sides if not a & b)
            for s, sides in buckets.items() if len(sides) > 1}


def bounded(pool, k):
    for j in range(min(k, pool.bit_count())+1):
        for group in combinations(bits(pool), j):
            yield sum(group)


def prefix_offers(live, blocks, b, k):
    cuts = set(bounded(live, min(k, 3*b)))
    if k > 3*b:
        for block in blocks:
            for inside in bounded(live & block, k):
                room = min(b, k - inside.bit_count())
                cuts.update(inside | extra for extra in bounded(live & ~block, room))
    return cuts


def limit(n, blocks, b, k):
    p = max((d.bit_count() for d in blocks), default=0)
    if k <= 3*b:
        return (n+1)**k
    return (n+1)**(3*b) + len(blocks)*(p+1)**k*(n+1)**b


def screen(adj, live, source, blocks, b, k, reference, stats):
    n, full = len(adj), sum(adj)
    cuts, mass = {}, 0
    generated = prefix_offers(live, blocks, b, k)
    assert generated == {s for s in source if not s & ~live and s.bit_count() <= k and
                         (s.bit_count() <= 3*b or any((s & ~d).bit_count() <= b for d in blocks))}
    assert len(generated) <= limit(live.bit_count(), blocks, b, k)
    for s in generated:
        f = sum(neighbourhood(adj, a) & live == s for a in components(adj, live ^ s))
        mass += f * max(0, f-1)
        stats['tested'] += 1
        if f >= 2:
            cuts[s] = f*(f-1)

    want = {s: w for s, w in reference.items() if s.bit_count() <= k and
            (s.bit_count() <= 3*b or any((s & d).bit_count() + b >= s.bit_count()
                                         for d in blocks))}
    assert cuts == want and mass == sum(want.values())
    assert 2*len(cuts) <= mass <= n*n*len(cuts)
    stats['queries'] += 1
    stats['ordered pairs'] += mass
    stats['omitted cuts'] += sum(s.bit_count() <= k for s in reference) - len(cuts)

    def certified(submitted):
        return submitted <= cuts.keys() and sum(reference[s] for s in submitted) == mass

    actual = set(cuts)
    assert certified(actual)
    # Deleting every name leaves no possible side, even at the empty prefix.
    assert full not in reference and not certified(actual | {full})
    for s in actual:
        assert not certified(actual - {s})
        stats['deletions rejected'] += 1
        for t in reference.keys() - actual:
            if reference[t] == reference[s]:
                fake = (actual - {s}) | {t}
                assert sum(reference[x] for x in fake) == mass and not certified(fake)
                stats['equal weight forgeries'] += 1
    return actual, mass


def recover(adj, edges, blocks, b, stats):
    n, full = len(adj), sum(adj)
    order = list(reversed(adj))
    live, reference = 0, {0: {}}
    for v in order:
        live |= v
        reference[live] = literal(adj, live)
    p = max(d.bit_count() for d in blocks)
    optimum = exact_width(n, edges)
    for k in range(n+1):
        source = offers(full, blocks, b, k)
        bound = (n+1)**(3*b) + len(blocks)*(p+1)**k*(n+1)**b
        assert len(source) <= bound
        screened = {u: screen(adj, u, source, blocks, b, k, ref, stats)
                    for u, ref in reference.items()}
        peak = max(mass for _, mass in screened.values())
        q = min(limit(n, blocks, b, k), peak // 2)
        assert max(len(cuts) for cuts, _ in screened.values()) <= q
        assert not screened[0][0]
        rows = stream(adj, order, k, lambda u, _: screened[u][0], None, stats, audit=False)
        panel = {0} | {s for row in rows for s in subsets(row, 0)}
        assert len(panel) <= (1+n*(q+q*q))*2**(k+1) + 1
        out = tape(adj, rows)
        if out is not None:
            assert k == optimum == measure(n, edges, out)
            stats['solved'] += 1
            return out
        assert k < optimum
        stats['rejections'] += 1
    raise AssertionError('no feasible budget')


def main():
    arbitrary, graphs, guided = Counter(), Counter(), Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if code >> i & 1]
            adj = adjacency(n, edges)
            full = sum(adj)
            # A union of connected components has no crossing edge.
            recover(adj, edges, list(components(adj, full)) or [0], 0, graphs)
            if n <= 4:
                refs = {u: literal(adj, u) for u in subsets(full, 0)}
                for blocks in (set(), {full & ~1, full & ~2}, {2 & full}):
                    for k in range(n+1):
                        source = offers(full, blocks, 0, k)
                        for u, ref in refs.items():
                            screen(adj, u, source, blocks, 0, k, ref, arbitrary)
    assert graphs['solved'] == 1100 and graphs['rejections']
    # In K(2,4) two overlapping blocks both qualify for the large side.
    adj = adjacency(6, [(i, j) for i in range(2) for j in range(2, 6)])
    for blocks, want in [([28, 56], 14), ([12, 48], 12)]:
        source = offers(63, blocks, 1, 4)
        cuts, mass = screen(adj, 63, source, blocks, 1, 4, literal(adj, 63), arbitrary)
        assert mass == want and (60 in cuts) == (want == 14)
    assert arbitrary['equal weight forgeries'] and arbitrary['omitted cuts']
    print('arbitrary block lists and overlap controls', dict(sorted(arbitrary.items())))
    print('labelled graphs through five', dict(sorted(graphs.items())))

    rng = Random(196102)
    for n in range(7):
        for i, source in enumerate(orders(n)):
            if n == 6 and i % 17:
                continue
            perm = list(range(n))
            rng.shuffle(perm)
            order = rename(source, perm)
            arcs = covers(n, order)
            adj = adjacency(n, arcs)
            p = max(1, n)
            tree = check(adj, 0, p, Counter())
            assert tree is not None
            blocks = list(pieces(tree, 0, p)) if n else [0]
            out = recover(adj, arcs, blocks, 1, guided)
            jumps, word = on_tape(n, order, arcs, out)
            valid = list(extensions(n, order))
            best, neg_tag = min((j, -tag) for j, tag, _ in valid)
            assert jumps == best and (jumps, -neg_tag, word) in valid
    print('shuffled orders through six, both optima and tie tag', dict(sorted(guided.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
