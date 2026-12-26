"""Check composition of threshold cuts without matching or rank restrictions.

The direct tests use occurrence deletion and enumeration of vertex colors.
The scan and canonicalization under test come from the numbered Python model.
"""
from collections import Counter
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path

spec = spec_from_file_location("slots", Path(__file__).with_name("urm-slot-audit.py"))
slots = module_from_spec(spec)
spec.loader.exec_module(slots)

SCORES = ((2, 0), (2, 1), (7, 0), (7, 1))


def safe(edges):
    """Delete a selected occurrence, including just one of any parallel copies."""
    for i, (a, b, rank, bit) in enumerate(edges):
        if bit:
            continue
        seen = {a}
        old = 0
        while len(seen) != old:
            old = len(seen)
            for j, (u, v, r, _) in enumerate(edges):
                if j != i and r >= rank and (u in seen or v in seen):
                    seen.update((u, v))
        if b in seen:
            return False
    return True


def colors(width, edges):
    private = sorted(slots.ghosts(edges))
    vertices = [*range(width), *private]
    for bits in product((0, 1), repeat=len(vertices)):
        yield dict(zip(vertices, bits)), bits[:width]


def analyze(width, edges):
    """All strict and weak cuts, and all tied difference vectors."""
    cuts = [set() for _ in SCORES]
    labels = [set(), set()]
    for color, pattern in colors(width, edges):
        diff = tuple(color[x] ^ color[y] for x, y, _, _ in edges)
        highest = max((e[2:] for e, d in zip(edges, diff) if d), default=())
        for i, t in enumerate(SCORES):
            if highest < t:
                cuts[i].add(pattern)
            if not i % 2 and highest <= t:
                labels[i//2].add(tuple(d for e, d in zip(edges, diff) if e[2:] == t))
    free = all(len(labels[i]) == 2**sum(e[2:] == t for e in edges)
               for i, t in enumerate(SCORES[::2]))
    return free, tuple(map(frozenset, cuts))


@lru_cache(maxsize=1024)
def compatible(left, right):
    def sums(a, b):
        return {tuple(i ^ j for i, j in zip(u, v)) for u in a for v in b}
    return all(sums(left[i+1], right[i+1]) <= sums(left[i], right[i]) for i in (0, 2))


def compress(width, edges, expected, cuts, stats):
    # Use a third, larger rank on some terminals, plus unused padding.
    bag = tuple((11 if i % 2 == 0 else 7, 0) for i in range(width)) + (slots.OFF,)
    exposed = {r for _, _, r, _ in edges} | {r for r, _ in bag if r >= 0}
    out = list(slots.finish(bag, edges, exposed, stats))
    assert len(out) == int(expected)
    if not out:
        return
    result, = out
    levels = sorted(result.retained)
    terminals, tree = result.row
    assert tuple((levels[r], d) if r >= 0 else slots.OFF for r, d in terminals) == bag
    decoded = tuple((x, y, levels[r], bit) for x, y, r, bit in tree)
    assert {r for _, _, r, _ in decoded} | {r for r, _ in bag if r >= 0} == result.retained
    assert analyze(width, decoded) == (True, cuts)
    stats["readbacks"] += 1
    stats["lost_values"] += len(exposed - result.retained)
    stats["branch_points"] += len(slots.ghosts(decoded))
    return decoded


def pieces(width, pairs, stats):
    for scores in product((None, *SCORES), repeat=len(pairs)):
        graph = tuple((*pair, *score) for pair, score in zip(pairs, scores) if score)
        free, cuts = analyze(width, graph)
        assert free == safe(graph)
        small = compress(width, graph, free, cuts, stats)
        stats["pieces"] += 1
        if free:
            yield graph, cuts, small


def shift(edges, count):
    return tuple((u-count if u < 0 else u, v-count if v < 0 else v, r, f)
                 for u, v, r, f in edges)


def check(width, left, right, stats):
    for (l, a, x), (r, b, y) in product(pieces(width, left, stats), pieces(width, right, stats)):
        full = l + shift(r, len(slots.ghosts(l)))
        reduced = x + shift(y, len(slots.ghosts(x)))
        ok = compatible(a, b)
        common = tuple(u & v for u, v in zip(a, b))
        assert ok == safe(full) == safe(reduced)
        assert analyze(width, full) == (ok, common)
        compress(width, reduced, ok, common, stats)
        stats["gluings"] += 1
        stats["parallel"] += len({e[:2] for e in reduced}) < len(reduced)
        stats["rejected"] += not ok
        stats["tied_losses"] += not ok and any(
            sum(e[2:] == t for e in full) > 1 for t in SCORES[::2])


def main():
    stats = Counter()
    check(0, [(-1, -1)], [], stats)
    check(1, [(0, -1), (0, -1)], [(0, -1)], stats)
    for width in (2, 3):
        star = [(i, -1) for i in range(width)]
        check(width, [*star, (0, 1)], [*star, (0, 1)] if width == 2 else star, stats)
    assert all(stats[k] for k in ("branch_points", "lost_values", "parallel", "tied_losses"))
    print(stats)


if __name__ == "__main__":
    main()
