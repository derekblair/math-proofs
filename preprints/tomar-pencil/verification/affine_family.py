"""Page 20. Exhaust the choices of distinguished column for the affine example."""

from collections import Counter
from itertools import combinations, product

from packing import DIRECTIONS, F, candidates, line, row, transversal

ROWS = tuple(transversal(row(*coords)) for coords in product(F, repeat=4))
LINES = tuple(line(*data) for data in product(range(4), DIRECTIONS, F))
BLOCKS = ROWS + LINES
INDEX = {block: i for i, block in enumerate(BLOCKS)}


def transversals():
    """Take one row per U symbol, forbidding repeated symbols in the other copies."""
    def visit(picked, occupied):
        if len(picked) == 9:
            yield picked
            return
        start = 9 * len(picked)
        for i in range(start, start + 9):
            if ROWS[i].isdisjoint(occupied):
                yield from visit(picked + (i,), occupied | ROWS[i])

    yield from visit((), frozenset())


def partitions(graphs):
    """Select the part containing the least unused row. No symbol order is counted."""
    through = [[] for _ in ROWS]
    masks = []
    for j, graph in enumerate(graphs):
        masks.append(sum(1 << r for r in graph))
        for r in graph:
            through[r].append(j)

    def visit(left, picked):
        if not left:
            yield picked
            return
        first = (left & -left).bit_length() - 1
        for j in through[first]:
            if masks[j] & left == masks[j]:
                yield from visit(left ^ masks[j], picked + (j,))

    yield from visit((1 << len(ROWS)) - 1, ())


def supports(choices):
    """Each bit records one spread before the distinguished column is specified."""
    hit = {(j, k): 0 for j, k in combinations(range(len(BLOCKS)), 2)
           if BLOCKS[j].isdisjoint(BLOCKS[k])}
    for n, option in enumerate(choices):
        assert len(option) == 10
        for pair in combinations(option, 2):
            hit[pair] |= 1 << n
    return hit


def witness(graphs, fixed, choices, alive):
    """Find nine rows meeting every surviving candidate in zero, one or six rows."""
    masks = []
    while alive:
        bit = alive & -alive
        option = choices[bit.bit_length() - 1]
        masks.append(sum(1 << r for r in option if r < len(ROWS)))
        alive ^= bit
    for graph in graphs:
        if any(pair in fixed for pair in combinations(graph, 2)):
            continue
        test = sum(1 << r for r in graph)
        if all((test & m).bit_count() in (0, 1, 6) for m in masks):
            return graph
    return None


def check():
    graphs = list(transversals())
    assert len(set(graphs)) == len(graphs) == 648
    choices = [tuple(sorted(INDEX[b] for b in spread))
               for spread in candidates(require_distinct_extra=False)]
    assert len(set(choices)) == len(choices) == 7776
    hit = supports(choices)
    assert len(hit) == 5184
    affine = [v for (j, k), v in hit.items() if j >= len(ROWS)]
    mixed = [v for (j, k), v in hit.items() if j < len(ROWS) <= k]
    internal = [(p, v) for p, v in hit.items() if p[1] < len(ROWS)]

    # At a fixed symbol, each pair of its nine rows has already been used.
    all_bits = (1 << len(choices)) - 1
    allowed = []
    for graph in graphs:
        forbidden = 0
        for pair in combinations(graph, 2):
            forbidden |= hit[pair]
        allowed.append(all_bits ^ forbidden)

    counts = Counter()
    for part in partitions(graphs):
        assert len(part) == 9
        alive = all_bits
        for j in part:
            alive &= allowed[j]
        if not all(mask & alive for mask in affine):
            counts["affine pair"] += 1
            continue
        if not all(mask & alive for mask in mixed):
            counts["mixed pair"] += 1
            continue
        fixed = {pair for j in part for pair in combinations(graphs[j], 2)}
        assert len(fixed) == 324
        if any(not (mask & alive) and p not in fixed for p, mask in internal):
            counts["row pair"] += 1
            continue
        assert witness(graphs, fixed, choices, alive) is not None, part
        counts["divisibility"] += 1

    assert counts == {"affine pair": 51840, "mixed pair": 11664,
                      "row pair": 144, "divisibility": 18}
    print(f"{len(graphs)} transversals, {len(choices)} possible spreads")
    print(f"{sum(counts.values())} partitions rejected: {dict(counts)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    check()
