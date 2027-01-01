"""Build one original-name witness per guided history, then prescribe root ranks.

Move every hidden level by a strictly increasing extension of the visible
code. Replay the resulting history on the common scale, and independently
restrict each successful root certificate to all nodes. Uses the Python
branch lists, numeric replay and named-path comparison of earlier audits.
"""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path
from typing import NamedTuple

from urm_nice import normalize

spec = spec_from_file_location("incidence", Path(__file__).with_name("urm-incidence-audit.py"))
inc = module_from_spec(spec)
spec.loader.exec_module(inc)
fiber, slots = inc.fiber, inc.slots


class Witness(NamedTuple):
    row: tuple
    ranks: dict
    pins: list
    source: inc.Source


def move(child, code, stats):
    """Interpolate between pins, preserving all internal comparisons."""
    levels = sorted(set(child.ranks.values()))
    assert child.pins == sorted(set(child.pins)) and set(child.pins) <= set(levels)
    assert len(code) == len(child.pins) and code == sorted(set(code))
    image = dict(zip(child.pins, code, strict=True))
    for x in levels:
        if x in image:
            continue
        pos = bisect_left(child.pins, x)
        if not code:
            image[x] = x
        elif pos == 0:
            image[x] = code[0] + x - child.pins[0]
        elif pos == len(code):
            image[x] = code[-1] + x - child.pins[-1]
        else:
            a, b = child.pins[pos-1:pos+1]
            image[x] = image[a] + Fraction(x-a, b-a) * (image[b]-image[a])
            stats["interpolated"] += 1
        stats["hidden"] += 1
    assert [image[x] for x in levels] == sorted(set(image.values()))
    return {v: image[x] for v, x in child.ranks.items()}


def align(i, node, maps, children, step, stats):
    if not children:
        return {}
    if len(children) == 1:
        child, = children
        if node.edge or not step:
            return child.ranks
        j, = node.children
        new, = maps[i].keys() - maps[j].keys()
        target = [2*k+1 for k in range(len(child.pins))]
        return move(child, target, stats) | {new: step-1}
    ranks = {}
    shared = sum(r >= 0 for r, _ in children[0].row[0])
    cursor = shared
    for child in children:
        bag, edges = child.row
        old = [r for r, _ in bag if r >= 0] + [e[2] for e in edges]
        code = step[:shared] + step[cursor:cursor+len(edges)]
        cursor += len(edges)
        pins = {}
        for x, z in zip(old, code, strict=True):
            assert pins.setdefault(x, z) == z
        for v, x in move(child, [pins[k] for k in range(len(child.pins))], stats).items():
            assert ranks.setdefault(v, x) == x
    assert cursor == len(step)
    stats["merged"] += 1
    return ranks


def dense(ranks):
    levels = sorted(set(ranks.values()))
    return {x: levels.index(k) for x, k in ranks.items()}


def replay(i, program, maps, width, pieces, m, ranks, inputs, stats):
    """Read the branch from original ranks and reconstruct the fixed support."""
    sources, cells = [], []
    for j, (trace, child) in zip(program[i].children, inputs, strict=True):
        key = inc.key(program[j].bag, m & pieces[j], ranks)
        assert key[1] == tuple(sorted(child.ranks.items()))
        sources.append((pieces[j], {key: child.source}))
        cells.append((pieces[j], {key: (trace, child.row, child.pins)}))
    trace = fiber.identify(i, program, maps, cells, m, ranks)
    source = inc.check_cell(program, i, width, maps, sources, pieces[i], m, ranks, stats)
    assert source is not None
    row, pins = slots.numeric(program, maps, width, i, m, ranks)
    return trace, Witness(row, ranks, pins, source)


def check(n, edges, bags, stats):
    program = normalize(n, edges, bags, [None]+[0]*(len(bags)-1))
    width = max(1, max(len(node.bag) for node in program))
    maps = fiber.schedule(program, width)
    pieces = []
    for node in program:
        piece = set().union(*(pieces[j] for j in node.children))
        if node.edge:
            piece.add(node.edge)
        pieces.append(piece)
    for matching in slots.core.matchings(edges):
        active = set().union(*matching)
        runs = []
        for i, node in enumerate(program):
            traces = {}
            selected = matching & pieces[i]
            for combo in product(*(runs[j].items() for j in node.children)):
                children = [child for _, child in combo]
                rows = [child.row for child in children]
                for step, row, _ in fiber.branches(i, node, maps, rows, width, matching, matching, stats):
                    if any((row[0][k][0] >= 0) != (x in active) for x, k in maps[i].items()):
                        continue
                    ranks = dense(align(i, node, maps, children, step, stats))
                    assert ranks.keys() == set(node.bag).union(*selected) & active
                    assert all(ranks[x] == ranks[y] for x, y in selected)
                    trace, out = replay(i, program, maps, width, pieces, selected, ranks, combo, stats)
                    assert trace == (tuple(t for t, _ in combo), step) and out.row == row
                    assert trace not in traces
                    traces[trace] = out
            runs.append(traces)
            stats["guided"] += len(traces)
        covered = set()
        for ranks in slots.reference.assignments((), matching):
            if not slots.reference.safe(edges, matching, ranks):
                stats["invalid"] += 1
                continue
            fixed = []
            for i, node in enumerate(program):
                selected = matching & pieces[i]
                local = dense({x: ranks[x] for x in set(node.bag).union(*selected) & active})
                trace, out = replay(i, program, maps, width, pieces, selected, local,
                                    [fixed[j] for j in node.children], stats)
                saved = runs[i][trace]
                assert saved.row == out.row and saved.source == out.source
                stats["other_order"] += saved.ranks != local
                stats["restricted"] += 1
                fixed.append((trace, out))
            covered.add(fixed[-1][0])
            stats["certificates"] += 1
        assert covered == runs[-1].keys()
        assert bool(covered) == slots.core.unique_matching(edges, matching)
        stats["root_histories"] += len(covered)
        stats["matchings"] += 1
    stats["graphs"] += 1


def main():
    stats = Counter()
    for bags in [[range(4)], [(0, 1), (0, 1, 2), (0, 1, 3)], [(0,), (0, 1, 2), (0, 3, 4)]]:
        pairs = sorted(set().union(*(set(combinations(bag, 2)) for bag in bags)))
        for mask in range(1 << len(pairs)):
            check(1+max(map(max, bags)), [e for i, e in enumerate(pairs) if mask >> i & 1], bags, stats)
    check(0, [], [()], stats)
    check(6, [(0, 2), (2, 3), (1, 3), (0, 4), (4, 5), (1, 5)],
          [(0, 1), (0, 1, 2, 3), (0, 1, 4, 5)], stats)
    check(8, [(0, 1), (2, 3), (4, 5), (6, 7)],
          [(0, 1), (0, 1, 2, 3), (0, 1, 4, 5), (0, 1, 6, 7)], stats)
    # Two disjoint paths between the same terminals and a third
    # child with matching partners. One whole segment must open.
    check(8, [(0, 2), (1, 2), (2, 6), (0, 3), (1, 3), (3, 7), (0, 4), (1, 5)],
          [(0, 1), (0, 1, 2, 6), (0, 1, 3, 7), (0, 1, 4, 5)], stats)
    check(6, [(0, 4), (1, 4), (2, 5), (3, 5), (4, 5), (1, 3)],
          [(0, 1, 2, 3), range(6)], stats)
    assert stats["readbacks"] == stats["guided"] + stats["restricted"]
    assert all(stats[k] for k in ("merged", "interpolated", "other_order", "invalid", "restored",
                                  "opened", "parallel", "two_private", "different_names"))
    print(stats)


if __name__ == "__main__":
    main()
