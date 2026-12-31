"""From one guide to a balanced numbering, prefix counts and both optima.

Each budget uses the same insertion order. Unrank full component pairs
only after counting them. Drop the ordered sides before generating heirs
and separator unions. Width and extension oracles run only in the tests.
"""

from collections import Counter
from itertools import combinations
from random import Random

from jump_joint_replay import extensions, on_tape
from jump_profiles_replay import covers, orders, rename
from jump_width_census_replay import census
from jump_width_completion_replay import exact_width, measure
from jump_width_detour_replay import candidate, shores
from jump_width_guide_replay import guide
from jump_width_holes_replay import adjacency, components, neighbourhood
from jump_width_inherit_replay import heir, small, tape
from jump_width_profiles_replay import bits


def insertion(adj, tree, stats):
    """At each level postpone a balancing guide bag until after all pieces."""
    pending, bags = [tree], []
    while pending:
        bag, children = pending.pop()
        bags.append(bag)
        pending.extend(children)
    cap = max(b.bit_count() for b in bags)
    bound = cap * len(adj).bit_length()
    order = []
    prefix = 0

    def visit(region, ancestors):
        nonlocal prefix
        if not region:
            return
        for bag in bags:
            cut = bag & region
            children = list(components(adj, region ^ cut))
            if all(2 * c.bit_count() <= region.bit_count() for c in children):
                break
        else:
            raise AssertionError('missing balancing bag')
        assert not neighbourhood(adj, region) & ~ancestors
        for child in children:
            visit(child, ancestors | cut)
        for v in bits(cut):
            assert not v & prefix
            prefix |= v
            order.append(v)
            outside = neighbourhood(adj, prefix)
            assert not outside & ~(ancestors | cut)
            assert outside.bit_count() <= bound
            stats['exterior peak'] = max(stats['exterior peak'], outside.bit_count())

    visit(sum(adj), 0)
    assert prefix == sum(adj)
    stats['reordered'] += order != list(adj)
    return order


def directory(adj, tree, order, k, stats):
    old, prev, bags = 0, set(), {0}
    for v in order:
        live = old | v
        count = census(adj, tree, live, k)
        triples = list(census(adj, tree, live, k, emit=True))
        assert len(triples) == len(set(triples)) == count
        freq = Counter(cut for cut, _, _ in triples)
        for cut, m in freq.items():
            f = shores(adj, live, cut).count(cut)
            assert m == f*(f-1) and f >= 2
        cuts = set(freq)
        assert 2*len(cuts) <= count <= len(cuts) * len(adj)**2
        stats['prefixes'] += 1
        stats['triples'] += count
        stats['cuts'] += len(cuts)
        stats['multiplicity above two'] += sum(m > 2 for m in freq.values())
        stats['zero counts'] += not count

        current = {heir(adj, old, v, b) for b in bags}
        for cut in cuts:
            current.add(cut | v)
            current.update(cut | t for t in prev)
        assert len(current) <= len(bags) + len(cuts)*(1+len(prev))
        bags = {b for b in current if b.bit_count() <= k+1}
        # Independent small-subset checks never contribute rows.
        want = Counter()
        for cut in small(live, k):
            f = shores(adj, live, cut).count(cut)
            if f >= 2:
                want[cut] = f*(f-1)
        assert freq == want
        necessary = {b for b in small(live, k+1) if candidate(adj, live, b)}
        assert necessary <= bags
        stats['extra rows'] += len(bags - necessary)
        old, prev = live, cuts
    return bags


def recover(n, edges, stats):
    adj = adjacency(n, edges)
    for g in range(n+1):
        tree = guide(n, edges, g)
        if tree is not None:
            break
    order = insertion(adj, tree, stats)
    stats['failed guides'] += g
    for k in range(g, n+1):
        rows = directory(adj, tree, order, k, stats)
        result = tape(adj, rows)
        if result is not None:
            stats['tapes'] += 1
            stats['records'] += len(result)
            return k, result
        stats['rejected budgets'] += 1
    raise AssertionError('no accepted budget')


def main():
    stats = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if code >> i & 1]
            w, result = recover(n, edges, stats)
            assert w == measure(n, edges, result) == exact_width(n, edges)
    print('all labelled graphs through five', dict(sorted(stats.items())))

    stats = Counter()
    rng = Random(19692)
    for n in range(7):
        for source in orders(n):
            perm = list(range(n))
            rng.shuffle(perm)
            order = rename(source, perm)
            arcs = covers(n, order)
            w, result = recover(n, arcs, stats)
            assert w == measure(n, arcs, result) == exact_width(n, arcs)
            jumps, word = on_tape(n, order, arcs, result)
            valid = list(extensions(n, order))
            optimum, neg_tag = min((j, -tag) for j, tag, _ in valid)
            assert jumps == optimum and (jumps, -neg_tag, word) in valid
    assert stats['tapes'] == 5232
    assert stats['multiplicity above two'] and stats['reordered'] and stats['extra rows']
    print('shuffled orders through six, both optima and tie tag', dict(sorted(stats.items())))

    stats = Counter()
    for n in (10, 17):
        for closed in (False, True):
            # Relabel a path or cycle so input order exposes a long frontier.
            p = [i//2 if i % 2 == 0 else (n+1)//2 + i//2 for i in range(n)]
            edges = list(zip(p, p[1:]))
            if closed:
                edges.append((p[-1], p[0]))
            w, result = recover(n, edges, stats)
            assert w == measure(n, edges, result) == 1+closed
            adj = adjacency(n, edges)
            raw = max(neighbourhood(adj, (1 << i)-1).bit_count() for i in range(n+1))
            assert raw > stats['exterior peak']
            stats['input peak'] = max(stats['input peak'], raw)
    print('interleaved paths and cycles', dict(sorted(stats.items())))

    # The initial trial cannot supply a guide on this graph. Its successor
    # works, though five further budgets fail before the optimum.
    stats = Counter()
    edges = list(combinations(range(7), 2))
    w, result = recover(7, edges, stats)
    assert w == measure(7, edges, result) == exact_width(7, edges) == 6
    assert stats['failed guides'] == 1 and stats['rejected budgets'] == 5
    print('failed first guide on a clique', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
