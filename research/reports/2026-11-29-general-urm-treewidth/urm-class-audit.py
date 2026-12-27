"""Compare every local fiber before summing over child rank cells.

The forward pass fixes one actual numeric cell per child and one accepted
numbered branch. At joins and active introductions it rebuilds every
parent order by weaving labelled child classes and testing numeric tags.
The reference instead enumerates parent assignments and restricts them.
"""
from collections import Counter
from itertools import combinations, product

from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from urm_nice import normalize

spec = spec_from_file_location("fiber", Path(__file__).with_name("urm-fiber-audit.py"))
fiber = module_from_spec(spec)
spec.loader.exec_module(fiber)
slots = fiber.slots


def weave(left, right):
    """Positions are dense parent ranks. An empty side means no class."""
    if not left and not right:
        yield ()
    if left:
        for rest in weave(left[1:], right):
            yield ((left[0], None),) + rest
    if right:
        for rest in weave(left, right[1:]):
            yield ((None, right[0]),) + rest
    if left and right:
        for rest in weave(left[1:], right[1:]):
            yield ((left[0], right[0]),) + rest


def classes(order, pins, labels):
    """Give each pinned level its value in this particular branch code."""
    assert len(pins) == len(labels)
    labels = dict(zip(pins, labels))
    return tuple((tuple(x for x, k in order if k == i), labels.get(i))
                 for i in sorted({k for _, k in order}))


def lift(left, right, stats):
    a, b = ({v for _, v in chain if v is not None} for chain in (left, right))
    expected = tuple((x if x in a else None, x if x in b else None) for x in sorted(a | b))
    for word in weave(left, right):
        stats["weaves"] += 1
        assert tuple(x for x, _ in word if x) == left
        assert tuple(y for _, y in word if y) == right
        tags = tuple((x[1] if x else None, y[1] if y else None) for x, y in word)
        if tuple(pair for pair in tags if pair != (None, None)) != expected:
            continue
        ranks = {}
        for i, (x, y) in enumerate(word):
            if x and y:
                stats["hidden_pin_ties"] += (x[1] is None) != (y[1] is None)
            for entry in (x, y):
                if entry:
                    for v in entry[0]:
                        assert ranks.setdefault(v, i) == i
        yield tuple(sorted(ranks.items()))


def parent_orders(i, node, maps, inputs, step, stats):
    if not inputs:
        yield ()
        return
    (_, order), (_, row, pins) = inputs[0]
    if len(inputs) == 2:
        (_, other), (_, _, more) = inputs[1]
        shared = sum(v >= 0 for v, _ in row[0])
        split = shared + len(row[1])
        a, b = sorted(set(step[:split])), sorted(set(step[:shared] + step[split:]))
        yield from lift(classes(order, pins, a), classes(other, more, b), stats)
    elif node.edge or not step:
        yield order
    else:
        j, = node.children
        x, = maps[i].keys() - maps[j].keys()
        left = classes(order, pins, range(1, 2*len(pins)+1, 2))
        yield from lift(left, (((x,), step-1),), stats)


def full_scan(piece, m, ranks, reverse):
    """Kruskal on original vertices by component labels, with both tie orders."""
    names = {x: x for x in ranks}
    active = [e for e in piece if all(x in ranks for x in e)]
    active.sort(reverse=reverse)
    active.sort(key=lambda e: (min(ranks[x] for x in e), e not in m), reverse=True)
    for u, v in active:
        a, b = names[u], names[v]
        if a == b:
            if (u, v) in m:
                return False
        else:
            names = {x: a if k == b else k for x, k in names.items()}
    return True


def check(n, edges, bags, parents, req, ban, stats):
    program = normalize(n, edges, bags, parents)
    width = max(1, max(len(x.bag) for x in program))
    maps = fiber.schedule(program, width)
    pending, scans = {}, Counter()
    for i, node in enumerate(program):
        sources = [pending.pop(j) for j in node.children]
        piece = set().union(*(s[0] for s in sources))
        if node.edge:
            piece.add(node.edge)
        # Record an exact location, including both child matching/order pairs.
        generated, expected = {}, {}
        for inputs in product(*(cells.items() for _, cells in sources)):
            child_ids = tuple(k for k, _ in inputs)
            rows = [row for _, (_, row, _) in inputs]
            selected = frozenset().union(*(k[0] for k in child_ids))
            for step, out, factor in fiber.branches(i, node, maps, rows, width,
                                                    req, piece-ban, scans):
                m = selected | {node.edge} if node.edge and step else selected
                location = child_ids, step, out
                assert location not in expected
                for (child_m, order), (_, _, pins) in inputs:
                    hidden = {k for _, k in order} - set(pins)
                    factor *= (-1)**(len(child_m) + len(hidden))
                expected[location] = factor
                for order in parent_orders(i, node, maps, inputs, step, stats):
                    assert (m, order) not in generated
                    generated[m, order] = location
        # Reference calculation. No interleavings or local signs are used.
        accepted, sums, sizes = {}, Counter(), Counter()
        for m in slots.core.matchings(piece):
            if (req & piece) - m or ban & m:
                continue
            for ranks in slots.reference.assignments(node.bag, m):
                ok = slots.reference.safe(piece, m, ranks)
                assert full_scan(piece, m, ranks, False) == ok
                assert full_scan(piece, m, ranks, True) == ok
                run = slots.numeric(program, maps, width, i, m, ranks)
                assert (run is not None) == ok
                if not ok:
                    stats["unsafe"] += 1
                    continue
                row, pins = run
                identity = m, tuple(sorted(ranks.items()))
                # The index used as a trace here is a child cell, not a history.
                location = (*fiber.identify(i, program, maps, sources, m, ranks), row)
                assert generated[identity] == location
                sign = (-1)**(len(m) + len(set(ranks.values()) - set(pins)))
                sums[location] += sign
                sizes[location] += 1
                assert identity not in accepted
                accepted[identity] = identity, row, pins
        assert generated.keys() == accepted.keys()
        assert dict(sums) == expected
        stats["nodes"] += 1
        stats["cells"] += len(accepted)
        stats["local_fibers"] += len(expected)
        stats["multiple"] += sum(v > 1 for v in sizes.values())
        stats["largest"] = max(stats["largest"], max(sizes.values(), default=0))
        if len(node.children) == 2:
            stats["join_fibers"] += len(expected)
            stats["multiple_join"] += sum(v > 1 for v in sizes.values())
        # The predecessor restriction routine reads (identity, row, pins).
        pending[i] = piece, accepted
    stats["roots"] += 1
    mass = Counter()
    for m, order in accepted:
        mass[m] += (-1)**(len(m) + len({r for _, r in order}))
    for m in slots.core.matchings(edges):
        if req <= m and not ban & m:
            unique = slots.core.unique_matching(edges, m)
            assert (m in mass) == unique and mass[m] == int(unique)
            stats["matched_roots"] += 1


def visible_hits():
    """Check every singleton-path test for two chains through length four."""
    masks = [xs for n in range(5) for xs in product((False, True), repeat=n)]
    moves = ((True, False), (False, True), (True, True))
    stats = Counter()
    for left, right in product(masks, repeat=2):
        mass = Counter()
        advanced = {move: Counter() for move in moves}
        for word in weave(left, right):
            shown = tuple((bool(x), bool(y)) for x, y in word if x or y)
            weight = (-1)**(len(word)-len(shown))
            mass[shown] += weight
            for move in moves:
                advanced[move][(move,)+shown] += weight
            stats["full merges"] += 1
        # Independently enumerate prescribed paths by consuming the visible
        # counts. A tie consumes one of each and contributes only one move.
        def paths(a, b):
            if not a and not b:
                yield ()
            for x, y in moves:
                if x <= a and y <= b:
                    for tail in paths(a-x, b-y):
                        yield ((x, y),) + tail

        pinned = list(paths(sum(left), sum(right)))
        assert len(set(pinned)) == len(pinned)
        sign = (-1)**(left.count(False)+right.count(False))
        assert dict(mass) == dict.fromkeys(pinned, sign)
        # Match one prescribed step before summing the residual paths.
        # Both zero on rejection and the two projection signs are possible.
        for actual, target, tail, z in product(moves, moves, pinned, (-1, 0, 1)):
            result = z * advanced[actual][(target,)+tail]
            assert result == (z*sign if actual == target else 0)
            stats["first-step tests"] += 1
        stats["masks"] += 1
        stats["visible paths"] += len(pinned)
    print("Singleton tests", stats)


def labelled_hits():
    """Compare full-chain contributions to masked path tests position by position."""
    masks = [xs for n in range(4) for xs in product((False, True), repeat=n)]
    stats = Counter()
    for left, right in product(masks, repeat=2):
        # Repeated labels are allowed. None alone denotes an unconsumed side.
        labels = [tuple((i % 2, live) for i, live in enumerate(side))
                  for side in (left, right)]
        targets = list(weave((True,)*sum(left), (True,)*sum(right)))
        sums = Counter()
        paths = Counter()
        for chain, path in zip(weave(*labels), weave(left, right), strict=True):
            # Compute the guard directly from labels, then independently
            # test the marked path, preserving invisible ties as one step.
            visible = tuple((True if a and a[1] else None, True if b and b[1] else None)
                            for a, b in chain if (a and a[1]) or (b and b[1]))
            marked = tuple((a or None, b or None) for a, b in path)
            picture = tuple(step for step in marked if step != (None, None))
            hidden = marked.count((None, None))
            assert visible == picture and len(chain)-len(visible) == hidden
            paths[marked] += 1
            for w, z in product(targets, (-7, 0, 11)):
                term = (-1)**(len(chain)-len(visible))*z if visible == w else 0
                assert term == (-1)**hidden * (z if picture == w else 0)
                sums[w, z] += term
                stats["hits" if visible == w else "misses"] += 1
            stats["chains"] += 1
        sign = (-1)**(left.count(False)+right.count(False))
        assert all(sums[w, z] == sign*z for w, z in sums)
        stats["repeated paths"] += sum(paths.values())-len(paths)
        stats["sums"] += len(sums)
        stats["masks"] += 1
    assert stats["misses"] and stats["repeated paths"]
    print("Labelled tests", stats)


def numeric_pins():
    """Recover both full and projected labels, including unequal numeric ties."""
    def directions(chain):
        return tuple((x is not None, y is not None) for x, y in chain)

    def rebuild(moves, left, right):
        a, b = iter(left), iter(right)
        result = tuple((next(a) if x else None, next(b) if y else None)
                       for x, y in moves)
        assert not tuple(a) and not tuple(b)
        return result

    stats = Counter()
    sides = [s for n in range(4) for s in product((None, 0, 1), repeat=n)]
    for left, right in product(sides, repeat=2):
        # Wrap a label so a consumed free class differs from an absent side.
        labels = [tuple((x,) for x in s) for s in (left, right)]
        pins = [tuple(x for x in s if x is not None) for s in (left, right)]
        targets = list(weave(*pins))
        totals = Counter()
        for chain in weave(*labels):
            assert rebuild(directions(chain), *labels) == chain
            tagged = [(x[0] if x else None, y[0] if y else None) for x, y in chain]
            view = tuple(pair for pair in tagged if pair != (None, None))
            path = directions(view)
            assert rebuild(path, *pins) == view
            stats["chains"] += 1
            stats["unequal ties"] += sum(x != y and None not in (x, y) for x, y in view)
            for target in targets:
                match = view == target
                assert match == (path == directions(target))
                stats["hits" if match else "misses"] += 1
                totals[target] += (-1)**(len(chain)-len(view)) if match else 0
            if view:
                # The direction guard alone would be invalid off the pin lists.
                wrong = tuple(tuple(None if x is None else 1-x for x in pair) for pair in view)
                assert directions(wrong) == path and wrong != view
                stats["wrong labels"] += 1
        sign = (-1)**(left.count(None)+right.count(None))
        assert len(totals) == len(targets) and all(total == sign for total in totals.values())
        stats["sums"] += len(targets)
        stats["pairs"] += 1
    assert stats["unequal ties"] and stats["wrong labels"]
    print("Numeric pins", stats)


def main():
    visible_hits()
    labelled_hits()
    numeric_pins()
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
        (8, [(0, 1), (2, 3), (4, 5), (6, 7)], [(), (0, 1), (2, 3), (4, 5), (6, 7)], [None, 0, 0, 0, 0]),
        (6, [(0, 2), (2, 3), (1, 3), (0, 4), (4, 5), (1, 5)],
         [(0, 1), (0, 1, 2, 3), (0, 1, 4, 5)], [None, 0, 0]),
        (5, [(0, 3), (1, 3), (2, 3), (0, 4)], [(0, 1, 2, 4), (0, 1, 2, 3)], [None, 0]),
        (6, [(0, 1), (2, 3), (4, 5)], [(4, 5), (), (0, 1), (2, 3)], [None, 0, 1, 1]),
    ]:
        for req, ban in [(set(), set()), (set(edges[:1]), set(edges[1:2])),
                         (set(edges[:1]), set(edges[:1]))]:
            check(n, edges, bags, parents, req, ban, stats)
    assert stats["hidden_pin_ties"] and stats["multiple_join"] and stats["unsafe"]
    print(stats)


if __name__ == "__main__":
    main()
