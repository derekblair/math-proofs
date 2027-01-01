"""Disintegrate numeric rank cells over complete numbered histories.

The unfiltered expansion records every choice before equal keys coalesce.
The second pass restricts each full rank assignment to its children and
recovers the same choices from *numeric* pins. Check each history fiber,
even if a different history cancels it at the same matching and key.
"""
from collections import Counter, defaultdict
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path

from urm_nice import normalize

spec = spec_from_file_location("slots", Path(__file__).with_name("urm-slot-audit.py"))
slots = module_from_spec(spec)
spec.loader.exec_module(slots)
core = slots.core


def schedule(program, width):
    """Use the least vacant slot when descending through a forget."""
    assert not program[-1].bag
    maps = [None] * len(program)
    maps[-1] = {}
    for i in reversed(range(len(program))):
        here = maps[i]
        assert set(here) == set(program[i].bag)
        assert len(here) == len(set(here.values()))
        for j in program[i].children:
            child = {x: here[x] for x in program[j].bag if x in here}
            for x in sorted(set(program[j].bag) - child.keys()):
                child[x] = min(set(range(width)) - set(child.values()))
            maps[j] = child
    return maps


def branches(i, node, maps, keys, width, required, allowed, scans):
    if not keys:
        yield None, ((slots.OFF,) * width, ()), 1
    elif node.edge:
        u, v = (maps[i][x] for x in node.edge)
        for take in (False, True):
            if (take and node.edge in allowed) or (not take and node.edge not in required):
                for row, sign in slots.edge(keys[0], u, v, take, scans):
                    yield take, row, -sign if take else sign
    elif len(keys) == 2:
        yield from slots.combine_codes(*keys, scans)
    else:
        j, = node.children
        x, = maps[i].keys() ^ maps[j].keys()
        add = x in maps[i]
        pos = (maps[i] if add else maps[j])[x]
        for index, (row, sign) in enumerate(slots.vertex(keys[0], pos, add, scans)):
            # Inactive first, then strict gaps alternating with ties.
            yield index, row, sign


def expand(i, node, maps, width, children, required, allowed, scans):
    terms = {}
    for combo in product(*(list(child.items()) for child in children)):
        trace = tuple(t for t, _ in combo)
        keys = [k for _, (k, _, _) in combo]
        matched = frozenset().union(*(m for _, (_, m, _) in combo))
        for step, key, sign in branches(i, node, maps, keys, width, required, allowed, scans):
            history = trace, step
            assert history not in terms
            m = matched | {node.edge} if node.edge and step else matched
            assert 2 * len(m) == len(set().union(*m))
            for x, pos in maps[i].items():
                assert key[0][pos][1] == int(any(x in e for e in m))
            for _, (_, _, factor) in combo:
                sign *= factor
            terms[history] = key, m, sign
    return terms


def restrict(program, j, edges, cells, matching, ranks):
    """Pull a child's compressed pin values back into the parent rank scale."""
    m = matching & edges
    live = set(program[j].bag).union(*m) & ranks.keys()
    scale = sorted({ranks[x] for x in live})
    local = tuple(sorted((x, scale.index(ranks[x])) for x in live))
    trace, row, pins = cells[m, local]
    return trace, row, [scale[p] for p in pins]


def identify(i, program, maps, children, m, ranks):
    node = program[i]
    inputs = [restrict(program, j, edges, cells, m, ranks)
              for j, (edges, cells) in zip(node.children, children)]
    if not inputs:
        step = None
    elif node.edge:
        step = node.edge in m
    elif len(inputs) == 2:
        # Occurrences are disjoint. Every shared active vertex occurs once.
        values = [ranks[x] for x in sorted(node.bag, key=maps[i].get) if x in ranks]
        for _, (_, edges), pins in inputs:
            values.extend(pins[r] for _, _, r, _ in edges)
        step = tuple(sum(y < x for y in values) for x in values)
    else:
        j, = node.children
        x, = maps[i].keys() ^ maps[j].keys()
        step = 0
        if x in maps[i] and x in ranks:
            pins = inputs[0][2]
            step = 1 + 2 * sum(p < ranks[x] for p in pins) + int(ranks[x] in pins)
    return tuple(trace for trace, _, _ in inputs), step


def check(n, edges, bags, parents, required, allowed, stats):
    program = normalize(n, edges, bags, parents)
    width = max(1, max(len(x.bag) for x in program))
    maps = schedule(program, width)
    pending = {}
    scans = Counter()
    for i, node in enumerate(program):
        children = [pending.pop(j) for j in node.children]
        terms = expand(i, node, maps, width, [x[0] for x in children], required, allowed, scans)
        sources = [(e, cells) for _, e, cells in children]
        piece = set().union(*(e for e, _ in sources))
        if node.edge:
            piece.add(node.edge)
        cells, masses, sizes = {}, Counter(), Counter()
        for matching in core.matchings(piece):
            m = frozenset(matching)
            if not (required & piece) <= m <= allowed:
                continue
            for ranks in slots.reference.assignments(node.bag, m):
                run = slots.numeric(program, maps, width, i, m, ranks)
                assert (run is not None) == slots.reference.safe(piece, m, ranks)
                if run is None:
                    stats["unsafe"] += 1
                    continue
                row, pins = run
                history = identify(i, program, maps, sources, m, ranks)
                assert terms[history][:2] == (row, m)
                assignment = m, tuple(sorted(ranks.items()))
                assert assignment not in cells
                cells[assignment] = history, row, pins
                masses[history] += (-1)**(len(m) + len(set(ranks.values()) - set(pins)))
                sizes[history] += 1
        assert set(terms) == set(masses)
        for history, (_, _, sign) in terms.items():
            assert masses[history] == sign
            if sizes[history] > 1:
                stats["multiple"] += 1
                stats["multiple_at_join"] += len(children) == 2
                stats["max_fiber"] = max(stats["max_fiber"], sizes[history])
        stats["accepted_cells"] += len(cells)
        stats["histories"] += len(terms)
        stats["nodes"] += 1
        pending[i] = terms, piece, cells

    # Count each matching separately, including the nonunique zero case.
    by_matching = defaultdict(int)
    for key, m, sign in terms.values():
        assert key == ((slots.OFF,) * width, ())
        by_matching[m] += sign
    for m in core.matchings(edges):
        if required <= m <= allowed:
            assert by_matching[frozenset(m)] == int(core.unique_matching(edges, m))
            stats["root_matchings"] += 1
    stats["roots"] += 1


def check_masks():
    """Project rational class positions, retaining ties at either visible side."""
    masks = [bits for n in range(5) for bits in product((False, True), repeat=n)]
    stats = Counter()
    for left, right in product(masks, repeat=2):
        images = Counter()
        for a, b in core.all_merges(len(left), len(right)):
            lv = tuple(x for x, visible in zip(a, left) if visible)
            rv = tuple(x for x, visible in zip(b, right) if visible)
            pins = sorted(set(lv + rv))
            key = tuple(pins.index(x) for x in lv), tuple(pins.index(x) for x in rv)
            images[key] += (-1)**len(set(a + b) - set(pins))
            stats["full_merges"] += 1
        sign = (-1)**(left.count(False) + right.count(False))
        expected = {p: sign for p in core.all_merges(sum(left), sum(right))}
        assert dict(images) == expected
        stats["visible_merges"] += len(expected)
        stats["mask_pairs"] += 1
    print(stats)


def main():
    check_masks()
    stats = Counter()
    for bags in [[range(4)], [(0, 1), (0, 1, 2), (0, 1, 3)],
                 [(0,), (0, 1, 2), (0, 3, 4)]]:
        pairs = sorted(set().union(*(set(combinations(bag, 2)) for bag in bags)))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            check(max(max(b) for b in bags)+1, edges, bags, [None] + [0]*(len(bags)-1),
                  set(), set(edges), stats)
    # Two hidden chains on disjoint inputs, a hidden chain split by a new
    # active pin, and a forgotten degree-three center whose slot is reused.
    for n, edges, bags in [
        (0, [], [()]),
        (6, [(0, 1), (2, 3), (4, 5)], [(), (0, 1), (2, 3), (4, 5)]),
        (5, [(0, 1), (2, 3), (3, 4)], [(0, 1), (2, 3, 4)]),
        (5, [(0, 3), (1, 3), (2, 3), (0, 4)], [(0, 1, 2, 4), (0, 1, 2, 3)]),
        (6, [(0, 2), (2, 3), (1, 3), (0, 4), (4, 5), (1, 5)],
         [(0, 1), (0, 1, 2, 3), (0, 1, 4, 5)]),
    ]:
        for req, ban in [(set(), set()), (set(edges[:1]), set(edges[1:2])),
                         (set(edges[:1]), set(edges[:1]))]:
            check(n, edges, bags, [None] + [0]*(len(bags)-1), req, set(edges)-ban, stats)
    assert stats["multiple_at_join"] and stats["max_fiber"] >= 13 and stats["unsafe"]
    print(stats)


if __name__ == "__main__":
    main()
