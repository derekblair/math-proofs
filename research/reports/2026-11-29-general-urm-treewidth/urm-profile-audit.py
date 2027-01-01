"""Unsigned level profiles, with multiplicity, at every history and root.

The forward pass only sees masks, rows and the input-scale survivor sets.
The comparison pass enumerates vertex orders. At the root, a third pass
peels bridge subsets on original edges without using ranks or forests.
"""
from collections import Counter, defaultdict
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path

from urm_nice import normalize

spec = spec_from_file_location("fiber", Path(__file__).with_name("urm-fiber-audit.py"))
fiber = module_from_spec(spec)
spec.loader.exec_module(fiber)
slots = fiber.slots


def paths(left, right):
    """Use bit 0 for a visible left step and bit 1 for a visible right step."""
    if not left and not right:
        yield ()
    if left:
        for tail in paths(left[1:], right):
            yield (int(left[0]), *tail)
    if right:
        for tail in paths(left, right[1:]):
            yield (2 * right[0], *tail)
    if left and right:
        for tail in paths(left[1:], right[1:]):
            yield (left[0] + 2 * right[0], *tail)


def merge(xs, ys, left, right):
    target = tuple((x in left) + 2 * (x in right) for x in sorted(left | right))
    for l, r in product(xs, ys):
        assert sum(l) == len(left) and sum(r) == len(right)
        for path in paths(l, r):
            if tuple(x for x in path if x) == target:
                yield tuple(map(bool, path))


def trim(masks, outcome):
    for mask in masks:
        assert sum(mask) == len(outcome.exposed)
        values = iter(sorted(outcome.exposed))
        yield tuple(bit and next(values) in outcome.retained for bit in mask)


def local(i, node, maps, inputs, width, required, allowed, scans):
    if not inputs:
        yield None, ((slots.OFF,) * width, ()), [()]
        return
    row, _, xs = inputs[0]
    if node.edge:
        x, y = (maps[i][u] for u in node.edge)
        for take in (False, True):
            if (take and node.edge not in allowed) or (not take and node.edge in required):
                continue
            for out in slots.edge_details(row, x, y, take, scans):
                yield take, out.row, list(trim(xs, out))
    elif len(inputs) == 2:
        other, _, ys = inputs[1]
        shared = sum(r >= 0 for r, _ in row[0])
        split = shared + len(row[1])
        for code, out in slots.combine_details(row, other, scans):
            left = set(code[:split])
            right = set(code[:shared] + code[split:])
            assert left | right == out.exposed
            yield code, out.row, list(trim(merge(xs, ys, left, right), out))
    else:
        j, = node.children
        x, = maps[i].keys() ^ maps[j].keys()
        add = x in maps[i]
        pos = (maps[i] if add else maps[j])[x]
        for step, out in enumerate(slots.vertex_details(row, pos, add, scans)):
            if add and step:
                old = set(range(1, 2 * slots.core.ranks(*row) + 1, 2))
                assert out.retained == old | {step-1}
                yield step, out.row, list(merge(xs, [(True,)], old, {step-1}))
            else:
                yield step, out.row, list(trim(xs, out))


def bridge_counts(edges):
    """Count ordered removals by number of nonempty batches, without signs."""
    @cache
    def visit(m):
        if not m:
            return Counter({0: 1})
        active = set().union(*m)
        bridges = []
        for e in m:
            a, b = e
            seen, stack = {a}, [a]
            while stack:
                x = stack.pop()
                for pair in edges:
                    if pair == e or x not in pair:
                        continue
                    u, v = pair
                    y = u if v == x else v
                    if y in active and y not in seen:
                        seen.add(y)
                        stack.append(y)
            if b not in seen:
                bridges.append(e)
        counts = Counter()
        for k in range(1, len(bridges)+1):
            for batch in combinations(bridges, k):
                for g, count in visit(m.difference(batch)).items():
                    counts[g+1] += count
        return counts
    return visit


def check(n, edges, bags, parents, req, ban, stats):
    program = normalize(n, edges, bags, parents)
    width = max(1, max(len(x.bag) for x in program))
    maps = fiber.schedule(program, width)
    pending, scans = {}, Counter()
    allowed = set(edges) - ban
    for i, node in enumerate(program):
        children = [pending.pop(j) for j in node.children]
        sources = [(e, cells) for _, e, cells in children]
        piece = set().union(*(e for e, _ in sources))
        if node.edge:
            piece.add(node.edge)
        bundles = {}
        for items in product(*(x[0].items() for x in children)):
            past = tuple(trace for trace, _ in items)
            inputs = [data for _, data in items]
            matched = frozenset().union(*(m for _, m, _ in inputs))
            for step, key, masks in local(i, node, maps, inputs, width, req, allowed, scans):
                trace = past, step
                m = matched | {node.edge} if node.edge and step else matched
                assert trace not in bundles and masks
                assert all(sum(l) == slots.core.ranks(*key) for l in masks)
                bundles[trace] = key, m, masks

        # Compare the exact multiset at a history, even if its final
        # row, weight and sign all coincide with another history's.
        direct, cells = defaultdict(Counter), {}
        for m in slots.core.matchings(piece):
            if not (req & piece) <= m <= allowed:
                continue
            for ranks in slots.reference.assignments(node.bag, m):
                if not slots.reference.safe(piece, m, ranks):
                    stats["unsafe"] += 1
                    continue
                row, pins = slots.numeric(program, maps, width, i, m, ranks)
                trace = fiber.identify(i, program, maps, sources, m, ranks)
                assert bundles[trace][:2] == (row, m)
                mask = tuple(x in pins for x in sorted(set(ranks.values())))
                direct[trace][mask] += 1
                cells[m, tuple(sorted(ranks.items()))] = trace, row, pins
        assert bundles.keys() == direct.keys()
        for trace, (_, _, masks) in bundles.items():
            assert Counter(masks) == direct[trace]
            assert abs(sum((-1)**l.count(False) for l in masks)) == 1
            stats["repeated_masks"] += len(masks) - len(direct[trace])
            stats["multi_profile"] += len(masks) > 1
            stats["max_profiles"] = max(stats["max_profiles"], len(masks))
            stats["internal_gaps"] += sum(False in l[1:-1] and l[0] and l[-1] for l in masks)
        pending[i] = bundles, piece, cells
        stats["nodes"] += 1
        stats["histories"] += len(bundles)
        stats["positions"] += len(cells)

    # Compare per matching before grouping by the requested statistics.
    actual, expected = Counter(), Counter()
    peel = bridge_counts(edges)
    for _, m, masks in bundles.values():
        for l in masks:
            assert not any(l)
            actual[m, len(l)] += 1
    for m in slots.core.matchings(edges):
        if req <= m <= allowed:
            for g, count in peel(m).items():
                expected[m, g] = count
            stats["root_matchings"] += 1
    assert actual == expected
    stats["root_positions"] += actual.total()
    stats["roots"] += 1
    stats["infeasible"] += not actual
    for weights in [{e: 0 for e in edges},
                    {e: (-2**100, 7, 0, 2**100)[j % 4] for j, e in enumerate(edges)}]:
        census = Counter()
        for row, m, masks in bundles.values():
            for l in masks:
                census[sum(weights[e] for e in m), len(m), len(l)] += 1
        target = Counter()
        for (m, g), count in expected.items():
            target[sum(weights[e] for e in m), len(m), g] += count
        assert census == target
        stats["censuses"] += 1


def main():
    stats = Counter()
    for bags in [[range(4)], [(0, 1), (0, 1, 2), (0, 1, 3)],
                 [(0,), (0, 1, 2), (0, 3, 4)]]:
        pairs = sorted(set().union(*(set(combinations(bag, 2)) for bag in bags)))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            check(max(max(b) for b in bags)+1, edges, bags, [None]+[0]*(len(bags)-1),
                  set(), set(), stats)
    for n, edges, bags, parents in [
        (0, [], [()], [None]),
        (10, [(2*i, 2*i+1) for i in range(5)],
         [(), (0, 1), (2, 3), (4, 5), (6, 7), (8, 9)], [None, 0, 0, 0, 0, 0]),
        (6, [(0, 2), (2, 3), (1, 3), (0, 4), (4, 5), (1, 5)],
         [(0, 1), (0, 1, 2, 3), (0, 1, 4, 5)], [None, 0, 0]),
        (5, [(0, 3), (1, 3), (2, 3), (0, 4)], [(0, 1, 2, 4), (0, 1, 2, 3)], [None, 0]),
        (6, [(0, 1), (2, 3), (4, 5)], [(4, 5), (), (0, 1), (2, 3)], [None, 0, 1, 1]),
        (6, [(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (4, 5), (3, 5)],
         [(2, 3), (0, 1, 2), (3, 4, 5)], [None, 0, 0]),
    ]:
        for req, ban in [(set(), set()), (set(edges[:1]), set(edges[1:2])),
                         (set(edges[:1]), set(edges[:1]))]:
            check(n, edges, bags, parents, req, ban, stats)
    assert stats["unsafe"] and stats["internal_gaps"] and stats["infeasible"]
    assert stats["max_profiles"] >= 541 and stats["repeated_masks"]
    print(stats)


if __name__ == "__main__":
    main()
