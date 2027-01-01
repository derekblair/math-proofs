"""Read a tree decomposition on demand from first discoveries at guide bags.

Keep only states, predecessor indices and child profile references during
search. In the reverse pass account for every position of the unfolded tree
before binarization. Cross-check against elimination and the eager tables.
"""

from collections import Counter, defaultdict
from functools import lru_cache, partial
from itertools import product
from typing import NamedTuple

from jump_leaf_dual_replay import (binary, dominates, induced, materialize,
                                   possibilities, solver, successors, vertices)
from jump_leaf_guide_replay import check
from jump_leaf_slack_replay import alphabet, optimum, upward
from jump_width_profiles_replay import shape, subsets, typical


class Row(NamedTuple):
    bag: int
    seen: int
    inputs: tuple  # A suffix of a profile for each active input, None elsewhere.
    output: tuple


class Table(NamedTuple):
    local: int
    region: int
    edges: frozenset
    boundary: int
    children: tuple
    steps: list  # In discovery order, (row, indices of immediate predecessors).
    roots: dict  # Retained output profile -> first full row serving it.


def offers(roots):
    """Index child suffixes by next positions, including legal repeats."""
    seen = set()
    choices = defaultdict(list)
    todo = list(roots)
    while todo:
        p = todo.pop()
        if p in seen:
            continue
        seen.add(p)
        after = successors(p)
        choices[p[0], after].append(p)
        if after:
            choices[p[0], (p,)].append(p)
            todo.extend(after)
    return choices


def project(mask, load, children):
    if len(children) == 1 and children[0][0] == mask:
        _, word, branches = children[0]
        return mask, typical((load,) + word), branches
    return mask, (load,), children


def allowance(a, region, boundary, mask):
    """Use either the common adhesion bound or a local cut callback."""
    return a(region, boundary, mask) if callable(a) else a


def search(a, stats):
    """Store proofs as a DAG. No copying, padding or tree assembly here."""
    @lru_cache(maxsize=256)
    def visit(guide, edges, cap, boundary=0):
        u, *branches = guide
        assert len(branches) <= 2 and (callable(a) or boundary.bit_count() <= a)
        local = induced(edges, u)
        children = tuple(visit(g, induced(edges, vertices(g)), cap, u & g[0])
                         for g in branches)
        steps, roots = [], {}
        book = Table(u, vertices(guide), edges, boundary, children, steps, roots)
        if any(not c.roots for c in children):
            return book
        by_next = [offers(c.roots) for c in children]
        known, groups = set(), defaultdict(dict)
        small = sorted(b for b in subsets(u, 0) if b.bit_count() <= cap)
        previous = {b: [] for b in small}

        def insert(b, pred):
            rows = [steps[j][0] for j in pred]
            seen = b
            for row in rows:
                seen |= row.seen
            options = []
            for i, c in enumerate(children):
                live = tuple(r.inputs[i] for r in rows if r.inputs[i] is not None)
                choices = by_next[i].get((b & c.boundary, live), [])
                options.append(choices if live else [None] + choices)
            keep = tuple(r.output for r in rows if r.seen & boundary & ~b)
            mask = b & boundary
            for ports in product(*options):
                size = b.bit_count() + sum(p[1][0] for p in ports if p)
                if size > cap:
                    continue
                limit = allowance(a, book.region, boundary, mask)
                high = upward(limit, cap, mask, size - mask.bit_count())
                out = project(mask, high, keep)
                row = Row(b, seen, ports, out)
                if row in known:
                    continue
                known.add(row)
                index = len(steps)
                assert all(j < index for j in pred)
                steps.append((row, pred))
                if seen == u and all(p in c.roots for p, c in zip(ports, children)):
                    groups[shape(out)].setdefault(out, index)

        for b in small:
            insert(b, ())
        for j, (row, _) in enumerate(steps):
            # Test every eligible ordered pair when its later member arrives.
            # Both members must introduce disjoint nonempty sets outside b.
            for b in small:
                fresh = row.seen & ~b
                if not fresh or b & row.seen & ~row.bag:
                    continue
                if any(e & fresh and e & ~row.seen for e in local):
                    continue
                if any(bool(fresh & c.boundary) != (p is not None)
                       for p, c in zip(row.inputs, children)):
                    continue
                insert(b, (j,))
                for k in previous[b]:
                    if not fresh & steps[k][0].seen:
                        insert(b, (j, k))
                        insert(b, (k, j))
                previous[b].append(j)

        for group in groups.values():
            # Compare only full rows. Keep the earliest of equivalent records.
            for p, i in group.items():
                if not any(dominates(q, p) and (j < i or not dominates(p, q))
                           for q, j in group.items() if i != j):
                    roots[p] = i
        stats['tables'] += 1
        stats['states'] += len(steps)
        stats['retained records'] += len(roots)
        return book

    return visit


def contract(profile, block, kept):
    """Replay prefix shortening on the actual blocks, with no loss of bags."""
    mask, word, _ = profile
    if len(kept) != 1 or kept[0][0][0] != mask:
        assert len(word) == 1
        return (block,), tuple(w for _, w in kept)
    (_, tail, _), (blocks, branches) = kept[0]
    loads, blocks = [word[0], *tail], [block, *blocks]
    while len(loads) > 1:
        if loads[0] == loads[1]:
            blocks[:2] = [blocks[0] + blocks[1]]
            del loads[1]
            break
        for j in range(2, len(loads)):
            lo, hi = sorted((loads[0], loads[j]))
            if all(lo <= x <= hi for x in loads[1:j]):
                start = int(loads[0] < loads[j])
                blocks[start:start+j] = [sum(blocks[start:start+j], ())]
                del loads[1:j]
                break
        else:
            break
    assert tuple(loads) == word
    return tuple(blocks), branches


def entries(profile):
    return len(profile[1]) + sum(map(entries, profile[2]))


def positions(tree):
    return 1 + sum(map(positions, tree[1:]))


def inspect(p, proof, a, cap, boundary, region):
    mask, loads, children = p
    blocks, branches = proof
    assert len(blocks) == len(loads) and len(children) == len(branches)
    for load, block in zip(loads, blocks):
        assert block and load in alphabet(allowance(a, region, boundary, mask),
                                          cap - mask.bit_count())
        for bag, hidden in block:
            assert bag & boundary == mask and (bag & ~boundary).bit_count() <= load
            assert all(not vertices(h) & boundary & ~mask for h in hidden)
    for q, w in zip(children, branches):
        inspect(q, w, a, cap, boundary, region)


def read(book, profile, a, cap, stats, *, start=None):
    """Unfold a single root and just the child records it requests."""
    if start is None:
        start = book.roots[profile]
    root = book.steps[start][0]
    assert root.seen == book.local and root.output == profile
    supplies = [read(child, p, a, cap, stats)
                for child, p in zip(book.children, root.inputs)]
    uses = [0] * len(supplies)
    overlap = 0

    def unfold(i, incoming):
        nonlocal overlap
        row, pred = book.steps[i]
        assert all(j < i for j in pred)
        kids = [book.steps[j][0] for j in pred]
        route = [[None] * len(incoming) for _ in kids]
        blocks, excess = [], []
        for n, (p, proof, child) in enumerate(zip(row.inputs, incoming, book.children)):
            active = [j for j, r in enumerate(kids) if r.seen & child.boundary & ~row.bag]
            if p is None:
                assert proof is None and not active
                continue
            assert row.bag & child.boundary == p[0]
            (first, *rest), branches = proof
            blocks.append(first)
            excess.append(len(first) - 1)
            live = tuple(kids[j].inputs[n] for j in active)
            if live == (p,):
                assert successors(p)
                # Carry forward a bare last bag. Its grafts were already used.
                next_blocks = (((first[-1][0], ()),), *rest)
                route[active[0]][n] = next_blocks, branches
                stats['repeats'] += 1
            else:
                assert live == successors(p)
                uses[n] += 1
                parts = ((tuple(rest), branches),) if rest else branches
                assert len(parts) == len(active)
                for j, part in zip(active, parts):
                    route[j][n] = part

        size = 1
        kept, dropped = [], []
        for j, k in enumerate(pred):
            proof, length = unfold(k, route[j])
            size += length
            if kids[j].seen & book.boundary & ~row.bag:
                kept.append((kids[j].output, proof))
            else:
                dropped.append(materialize(proof))
        assert size <= (i + 1) * max(1, (row.seen & ~row.bag).bit_count())
        peak = max(excess, default=0)
        overlap += sum(excess) - peak
        path = []
        for t in range(peak + 1):
            bag, grafts = row.bag, []
            for block in blocks:
                bag |= block[min(t, len(block)-1)][0]
                if t < len(block):
                    grafts.extend(block[t][1])
                else:
                    stats['padding copies'] += 1
            if t == peak:
                grafts.extend(dropped)
            path.append((bag, tuple(grafts)))
        mask = row.bag & book.boundary
        load = (row.bag & ~book.boundary).bit_count() + sum(
            p[1][0] for p in row.inputs if p)
        limit = allowance(a, book.region, book.boundary, mask)
        high = min(v for v in alphabet(limit, cap-mask.bit_count()) if v >= load)
        assert project(mask, high, tuple(p for p, _ in kept)) == row.output
        if high > load:
            stats['rounded steps'] += 1
            if len(book.children) == 2 and book.boundary:
                stats['rounded interior steps'] += 1
        return contract(row.output, tuple(path), kept), size

    proof, size = unfold(start, supplies)
    assert uses == list(map(entries, root.inputs))
    inspect(profile, proof, a, cap, book.boundary, book.region)
    tree = materialize(proof)
    # Every first input use contributes only the excess over a single bag.
    # When two blocks have excess, simultaneous padding saves the smaller.
    total = size + sum(positions(materialize(w)) for w in supplies)
    assert positions(tree) == total - sum(uses) - overlap
    check(binary(tree), book.region, book.edges, cap)
    stats['records read'] += 1
    stats['local positions'] += size
    stats['entries consumed'] += sum(uses)
    stats['overlap saved'] += overlap
    return proof


def reconstruct(table, guide, a, cap, stats, *, start=None):
    before = stats.copy()
    output = next(iter(table.roots)) if start is None else table.steps[start][0].output
    proof = read(table, output, a, cap, stats, start=start)
    delta = stats - before
    assert delta['records read'] == positions(guide)
    tree = materialize(proof)
    assert positions(tree) == (delta['local positions'] - delta['entries consumed']
                               - delta['overlap saved'])
    stats['actual positions'] += positions(tree)
    return tree


def sweep(label, guide, graphs, a, capacities):
    stats = Counter()
    visit = search(a, stats)
    eager = solver(Counter(), partial(upward, a))
    u = vertices(guide)
    n = u.bit_count()
    assert u == (1 << n)-1
    check(guide, u, possibilities(guide), n)
    for edges in graphs:
        target = optimum(n, edges)
        stats['graphs'] += 1
        for cap in capacities:
            table = visit(guide, edges, cap)
            stats['decisions'] += 1
            assert bool(table.roots) == (target < cap), (edges, cap, target)
            if not table.roots:
                continue
            reconstruct(table, guide, a, cap, stats)
            stats['accepted'] += 1
            # Compare *internal* antichains too. Equivalent representatives
            # can differ when the order of discovery changes.
            for g, child in zip(guide[1:], table.children):
                old = eager(g, child.edges, cap, child.boundary)
                for src, dst in ((old, child.roots), (child.roots, old)):
                    for p in src:
                        assert any(shape(p) == shape(q) and dominates(q, p) for q in dst)
                        stats['record comparisons'] += 1
    assert stats['accepted'] and stats['accepted'] < stats['decisions']
    print(label, dict(sorted(stats.items())), flush=True)
    return stats


def prescribed():
    """Read a specified pair even if another row gave its output earlier."""
    three = (0, (0, 6), ((1, (5,), ()), (2, (5,), ())))
    two = (0, (0, 2), ((1, (2,), ()), (2, (2,), ())))
    stats = Counter()
    visit = search(2, stats)
    for n, right, target in ((7, (3, (35,), (67,)), two),
                             (8, (3, (99,), (131,)), three)):
        guide = (3, (3, (15,), (19,)), right)
        edges = frozenset(x | (1 << j) for x in (1, 2) for j in range(2, n))
        check(guide, (1 << n)-1, edges, n)
        assert optimum(n, edges) == 2
        book = visit(guide, edges, 8)
        assert book.roots
        assert three in book.children[0].roots and target in book.children[1].roots
        matches = [i for i, (r, _) in enumerate(book.steps)
                   if r.seen == 3 and r.inputs == (three, target)]
        if n == 7:
            assert matches
            tree = reconstruct(book, guide, 2, 8, stats, start=matches[0])
            assert stats['rounded interior steps'] == 3 and positions(tree) == 4
            assert stats['local positions'] == 28 and stats['entries consumed'] == 24
        else:
            # Both sides now demand six at the fork. Without rounding a
            # direct common realization needs only three hubs per side.
            assert not matches
            check(binary((0, (252, (253,), (254,)))), 255, edges, 8)
            reconstruct(book, guide, 2, 8, stats)
    print('prescribed pairs on five and six common neighbours', dict(sorted(stats.items())))


def main():
    # Both children are genuine forks with three different incident cuts.
    guide = (5, (7, (11,), (22,)), (37, (97,), (164,)))
    choices = sorted(possibilities(guide))
    edges = (frozenset(e for i, e in enumerate(choices) if code >> i & 1)
             for code in range(0, 1 << len(choices), 127))
    stats = sweep('balanced guide on eight names', guide, edges, 2, (1, 2, 3))
    assert all(stats[k] for k in ('repeats', 'padding copies', 'overlap saved'))

    # Both child tables have a common two-name boundary and separate hubs.
    # Keep three common neighbours fixed, varying the others independently.
    guide = (3, (3, (31,), (35,)), (3, (67,), (131,)))
    core = frozenset(x | y for x in (1, 2) for y in (4, 8, 16))
    graphs = (core.union(x | y for x in (1, 2) for y, mask in zip((32, 64, 128), contact)
                        if x & mask) for contact in product(range(4), repeat=3))
    sweep('balanced common boundary', guide, graphs, 2, (2, 3, 8))
    prescribed()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
