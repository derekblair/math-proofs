"""Recover vertex-labelled orders from individual guided profile positions.

Use the existing Python profile program for the output list, but preserve
the complete sequence of side choices while reading each list position.
Check the inverse by restriction and compare to direct order enumeration.
"""
from collections import Counter
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path

from urm_nice import normalize

spec = spec_from_file_location("profiles", Path(__file__).with_name("urm-profile-audit.py"))
profiles = module_from_spec(spec)
spec.loader.exec_module(profiles)
slots = profiles.slots


def route(left, right):
    return tuple((x in left) + 2 * (x in right) for x in sorted(left | right))


@cache
def routes(a, b):
    """All full directions in the order used by profiles.paths."""
    if not a and not b:
        return ((),)
    return tuple((step, *tail) for step in (1, 2, 3)
                 if (a or step == 2) and (b or step == 1)
                 for tail in routes(a - bool(step & 1), b - bool(step & 2)))


def restriction(order, ground):
    values = sorted({k for x, k in order if x in ground})
    return tuple((x, values.index(k)) for x, k in order if x in ground)


def lift(left, right, target, stats):
    # Only the direction lists, never numeric tags on classes, drive this test.
    (_, a, l), (_, b, r) = left, right
    for path in routes(len(l), len(r)):
        ranks = [{}, {}]
        visible = []
        for k, step in enumerate(path):
            mark = 0
            for j, mask in enumerate((l, r)):
                if step & (1 << j):
                    i = len(ranks[j])
                    ranks[j][i] = k
                    mark |= int(mask[i]) << j
            if mark:
                visible.append(mark)
        if tuple(visible) != target:
            continue
        parent = {}
        for child, lookup in zip((a, b), ranks):
            for x, i in child:
                assert parent.setdefault(x, lookup[i]) == lookup[i]
        order = tuple(sorted(parent.items()))
        # Recover both children and every full direction from the parent alone.
        sides, pins = [], []
        for child, mask in ((a, l), (b, r)):
            assert restriction(order, dict(child)) == child
            sides.append({parent[x] for x, _ in child})
            pins.append({parent[x] for x, i in child if mask[i]})
        assert route(*sides) == path and route(*pins) == target
        stats["recovered_paths"] += 1
        stats["hidden_ties"] += len((sides[0] & sides[1]) - (pins[0] | pins[1]))
        stats["mixed_ties"] += len((sides[0] & sides[1]) & (pins[0] ^ pins[1]))
        stats["shared_vertices"] += len(dict(a).keys() & dict(b).keys())
        yield order


def decode(i, node, maps, xs, step, stats):
    if not xs:
        yield ()
        return
    row, order, mask = xs[0]
    if len(xs) == 2:
        shared = sum(k >= 0 for k, _ in row[0])
        split = shared + len(row[1])
        m = route(set(step[:split]), set(step[:shared] + step[split:]))
        yield from lift(xs[0], xs[1], m, stats)
    elif node.edge or not step:
        yield order
    else:
        j, = node.children
        x, = maps[i].keys() - maps[j].keys()
        m = route(set(range(1, 2 * sum(mask) + 1, 2)), {step - 1})
        yield from lift(xs[0], (None, ((x, 0),), (True,)), m, stats)


def guided(program, maps, width, m, stats):
    active = set().union(*m)
    pending, scans = {}, Counter()
    for i, node in enumerate(program):
        children = [pending.pop(j) for j in node.children]
        ground = (active & set(node.bag)).union(*(c[0] for c in children))
        piece = set().union(*(c[1] for c in children))
        if node.edge:
            piece.add(node.edge)
        selected = m & piece
        points = {}
        for xs in product(*(c[2] for c in children)):
            inputs = [(row, None, [mask]) for row, _, mask in xs]
            codes = set()
            for step, row, masks in profiles.local(i, node, maps, inputs, width, m, m, scans):
                if any((row[0][j][0] >= 0) != (v in active) for v, j in maps[i].items()):
                    continue
                if len(xs) == 2:
                    old = xs[0][0]
                    n = sum(k >= 0 for k, _ in old[0])
                    direction = route(set(step[:n+len(old[1])]), set(step[:n] + step[n+len(old[1]):]))
                    assert direction not in codes
                    codes.add(direction)
                    stats["join_codes"] += 1
                stats["repeats_in_block"] += len(masks) - len(set(masks))
                for order, mask in zip(decode(i, node, maps, xs, step, stats), masks, strict=True):
                    assert order not in points
                    assert set(dict(order)) == ground
                    assert {v for _, v in order} == set(range(len(mask)))
                    points[order] = row, mask
        # The direct comparison is independent of the placement recursion.
        direct = set()
        for ranks in slots.reference.assignments(node.bag, selected):
            if ranks.keys() != ground or not slots.reference.safe(piece, selected, ranks):
                continue
            order = tuple(sorted(ranks.items()))
            assert order not in direct
            direct.add(order)
            row, pins = slots.numeric(program, maps, width, i, selected, ranks)
            assert points[order] == (row, tuple(k in pins for k in sorted(set(ranks.values()))))
        assert direct == points.keys()
        pending[i] = ground, piece, [(row, order, mask) for order, (row, mask) in points.items()]
        stats["pieces"] += 1
        stats["positions"] += len(points)
    stats["root_orders"] += len(points)
    stats["rejected"] += not points
    stats["matchings"] += 1
    return sum((-1)**(len(m) + len(mask)) for _, mask in points.values())


def indices(program, maps, width, edges, weights, req, ban, winners, top, stats):
    """Extra masks intersect the original constraints. Fix the original top."""
    allowed = frozenset(edges) - ban
    # A nonedge and a repeated decision exercise both degenerate branches.
    extra = (-2, -1)
    decisions = [extra, *edges, *edges[:1]]
    initial = allowed | {extra}

    @cache
    def probe(q, d):
        forced = req | q
        if not forced <= set(edges):
            stats["absent_edges"] += 1
            return Counter()
        forbidden = set(edges) - (allowed & d)
        row = list(slots.evaluate(program, maps, width, weights, forced, forbidden, Counter()))[-1]
        stats["table_probes"] += 1
        if not row:
            return Counter()
        (score, histogram), = row.values()
        assert score <= top
        if score < top:
            stats["lower_optima"] += 1
            return Counter()
        return histogram

    for k in [None, *sorted({len(m) for m in winners})]:
        family = [m for m in winners if k is None or len(m) == k]
        family.sort(key=lambda m: tuple(e in m for e in decisions))

        def count(q, d):
            poly = probe(q, d)
            answer = poly.total() if k is None else poly[k]
            assert answer == sum(q <= m <= d for m in family)
            return answer

        assert count(frozenset(), initial) == len(family)
        assert count(frozenset({extra}), initial) == 0
        for i, m in enumerate(family):
            q, d, rank = frozenset(), initial, 0
            for e in decisions:
                if e in m:
                    rank += count(q, d - {e})
                    q = q | {e}
                else:
                    d = d - {e}
            assert rank == i and q == m
            q, d = frozenset(), initial
            for e in decisions:
                skip = count(q, d - {e})
                if rank < skip:
                    d = d - {e}
                else:
                    q = q | {e}
                    rank -= skip
            assert rank == 0 and q == m
            stats["size_indices" if k is not None else "all_indices"] += 1


def check(n, edges, bags, parents, stats):
    program = normalize(n, edges, bags, parents)
    width = max(1, max(len(node.bag) for node in program))
    maps = profiles.fiber.schedule(program, width)
    mass = {}
    for m in slots.core.matchings(edges):
        mass[m] = guided(program, maps, width, m, stats)
        assert mass[m] == int(slots.core.unique_matching(edges, m))
    for weights in [{e: 0 for e in edges},
                    {e: (2**90, -4, 0, -2**90)[i % 4] for i, e in enumerate(edges)}]:
        for req, ban in [(set(), set()), (set(edges[:1]), set(edges[1:2]))]:
            expected = {}
            for m, count in mass.items():
                if count and req <= m and not ban & m:
                    slots.plus(expected, ((slots.OFF,) * width, ()), sum(weights[e] for e in m),
                               len(m), count)
            actual = list(slots.evaluate(program, maps, width, weights, req, ban, Counter()))[-1]
            assert actual == expected
            stats["histograms"] += 1
            if actual:
                (top, _), = actual.values()
                winners = [m for m, count in mass.items() if count and req <= m and not ban & m
                           and sum(weights[e] for e in m) == top]
                indices(program, maps, width, edges, weights, req, ban, winners, top, stats)
    stats["graphs"] += 1


def main():
    stats = Counter()
    for bags in [[range(4)], [(0, 1), (0, 1, 2), (0, 1, 3)], [(0,), (0, 1, 2), (0, 3, 4)]]:
        pairs = sorted(set().union(*(set(combinations(bag, 2)) for bag in bags)))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            check(max(max(b) for b in bags)+1, edges, bags, [None]+[0]*(len(bags)-1), stats)
    for args in [
        (0, [], [()], [None]),
        (6, [(0, 2), (2, 3), (1, 3), (0, 4), (4, 5), (1, 5)],
         [(0, 1), (0, 1, 2, 3), (0, 1, 4, 5)], [None, 0, 0]),
        (6, [(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (4, 5), (3, 5)],
         [(2, 3), (0, 1, 2), (3, 4, 5)], [None, 0, 0]),
        (10, [(2*i, 2*i+1) for i in range(5)],
         [(), (0, 1), (2, 3), (4, 5), (6, 7), (8, 9)], [None, 0, 0, 0, 0, 0]),
        (8, [(0, 1), (2, 3), (4, 5), (6, 7)],
         [(0, 1), (0, 1, 2, 3), (0, 1, 4, 5), (0, 1, 6, 7)], [None, 0, 0, 0]),
    ]:
        check(*args, stats)
    assert all(stats[k] for k in ("repeats_in_block", "hidden_ties", "mixed_ties",
                                  "shared_vertices", "rejected", "lower_optima", "absent_edges"))
    print(stats)


if __name__ == "__main__":
    main()
