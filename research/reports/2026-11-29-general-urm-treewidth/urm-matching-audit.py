"""Count matching guards and edge score preparation against direct predicates."""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path


spec = spec_from_file_location("score", Path(__file__).with_name("urm-score-audit.py"))
score = module_from_spec(spec)
spec.loader.exec_module(score)
wires, value = score.gate.wires, score.gate.value


def drop_guard(g, active, covered):
    return g.either(g.xor(active, 1), covered)


def check_drop(active, covered, stats):
    g = score.Signed()
    ok = drop_guard(g, active, covered)
    assert ok == (not active or covered) and g.count == 2
    stats["drop guards"] += 1
    stats["drop gates"] += g.count


def edge_guard(g, active, covered, x, y, take, d, a, b):
    """The incident slots are fixed, including when x and y coincide."""
    different = 0
    for p, q in zip(wires(d, a), wires(d, b), strict=True):
        different = g.either(different, g.xor(p, q))
    same = g.xor(different, 1)
    free = g.xor(g.either(covered[x], covered[y]), 1)
    ok = g.either(g.xor(take, 1), g.both(free, same))
    live = g.both(active[x], active[y])
    updated = [g.either(c, g.both(take, int(i in (x, y)))) for i, c in enumerate(covered)]
    return same, live, ok, updated


def check_guard(active, covered, x, y, take, d, a, b, stats):
    g = score.Signed()
    same, live, ok, updated = edge_guard(g, active, covered, x, y, take, d, a, b)
    assert same == (a == b)
    assert live == (active[x] and active[y])
    assert ok == (not take or (not covered[x] and not covered[y] and a == b))
    expected = list(covered)
    if take:
        expected[x] = expected[y] = 1
    assert updated == expected and g.count == 2*d+1+6+2*len(covered)
    stats["edge guards"] += 1
    stats["guard gates"] += g.count
    stats["inactive skips"] += not live and not take
    stats["blocked active takes"] += live and not ok
    stats["permitted active takes"] += live and ok and take


def edge_words(g, d, a, b, take, old):
    """Compare the carry, switched minimum and every score word in order."""
    p, q = wires(d, a), wires(d, b)
    first = g.wins([0]+q, [0]+p)
    low = [g.xor(y, g.both(first, g.xor(x, y))) for x, y in zip(p, q, strict=True)]
    words = [[g.xor(selected, 1)]+wires(d, rank) for rank, selected in old]
    words.append([g.xor(take, 1)]+low)
    return first, words


def check_words(d, a, b, take, old, stats):
    g = score.Signed()
    first, words = edge_words(g, d, a, b, take, old)
    assert first == (a <= b) and value(words[-1][1:]) == min(a, b)
    expected = [2*rank+1-selected for rank, selected in old]
    expected.append(2*min(a, b)+1-take)
    assert [value(z) for z in words] == expected
    assert g.count == 6*(d+1)+3*d+len(old)+1
    stats["word trials"] += 1
    stats["ties"] += a == b
    stats["score words"] += len(words)
    stats["word gates"] += g.count


def main():
    stats = Counter()
    for active, covered in product((0, 1), repeat=2):
        check_drop(active, covered, stats)
    # Arbitrary masks, including unreachable ones. A shared slot has one rank.
    for size in range(1, 4):
        masks = list(product((0, 1), repeat=size))
        for x, y in product(range(size), repeat=2):
            for d in range(4):
                for a, b in product(range(1 << d), repeat=2):
                    if x == y and a != b:
                        continue
                    for active, covered, take in product(masks, masks, (0, 1)):
                        check_guard(active, covered, x, y, take, d, a, b, stats)
    for d in range(8):
        ranks = range(1 << d)
        for a, b, take in product(ranks, ranks, (0, 1)):
            check_words(d, a, b, take, (), stats)
            if d <= 2:
                for m in (1, 2):
                    for old in product(product(ranks, (0, 1)), repeat=m):
                        check_words(d, a, b, take, old, stats)
    assert all(stats[k] for k in ("inactive skips", "blocked active takes", "permitted active takes"))
    print("Exhaustive local guards and scores", stats)

    # Carry boundaries and the two extremes of the unsigned range.
    wide = Counter()
    for d in (8, 31, 64, 111, 255):
        half = 1 << (d-1)
        ranks = (0, 1, half-1, half, half+1, 2*half-1)
        old = tuple(product(ranks, (0, 1)))
        for a, b, take in product(ranks, ranks, (0, 1)):
            check_guard((1, 0, 1), (0, 1, 0), 0, 2, take, d, a, b, wide)
            check_words(d, a, b, take, old, wide)
    print("Wider ranks", wide)


if __name__ == "__main__":
    main()
