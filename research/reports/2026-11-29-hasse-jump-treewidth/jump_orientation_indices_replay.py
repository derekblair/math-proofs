"""Cross-check representatives from two different undirected presentations.

Use literal extensions for the independent optimum oracle. Prefix counts
in this replay come from explicit families, bypassing signed arithmetic.
"""

from collections import Counter
from itertools import permutations
from random import Random

from jump_automatic_replay import realize
from jump_binary_index_replay import encode, walk
from jump_orientation_replay import feasible
from jump_orientation_tape_replay import blocks, execute, orders, postorder, source
from jump_slot_machine_replay import flags, machine


def presentations(n, covers, rng):
    term, k = source(n, covers, rng)
    yield k, [op for _, op in postorder(term)]
    # The second presentation gives every vertex a private colour.
    # Use a different palette size even on asymmetric graphs.
    tape = [(0, n, 0)]
    for x in reversed(range(n)):
        tape.extend([(1, x, x), (2, 0, 0)])
    tape.extend((4, x, y) for x, y in sorted(covers))
    yield n+2, tape


def oriented(n, order, k, tape):
    rows = [[(x, y) in order for y in range(n)] for x in range(n)]
    stack = []
    for _, out, _ in blocks(k, rows, tape):
        for op in out:
            execute(stack, op, 4*k, True)
    (colors, arcs), = stack
    assert colors.keys() == set(range(n))
    return arcs


def actual(order, w):
    return frozenset(set(zip(w, w[1:])) & order)


def indices(n, order, graph, best, pad, stats):
    family = feasible(n, graph)
    assert max(map(len, family)) == best
    result = []
    for j in range(n+1):
        words = {flags(n, s): s for s in family if len(s) == j}
        assert len(words) == sum(len(s) == j for s in family)

        def count(prefix):
            return sum(w[:len(prefix)] == prefix for w in words)

        for i, target in enumerate(sorted(words)):
            bits, lower = walk(2*n, count, encode(i, pad), False, True, stats)
            assert bits == target and lower == i
            square = list(machine(n, order, bits))[-1]
            selected = {divmod(q, n) for q, hit in enumerate(square) if hit}
            assert selected == words[target]
            if j == best:
                w = tuple(realize(n, order, graph, selected))
                assert actual(order, w) == selected
                result.append(w)
                selected = actual(order, w)
            assert walk(2*n, count, flags(n, selected), True, True, stats) == (bits, i)
            stats["round trips"] += 1
    return result


def main():
    rng = Random(196470)
    stats = Counter()
    for n in range(6):
        for order, covers in orders(n):
            extensions = [w for w in permutations(range(n))
                          if all(w.index(a) < w.index(b) for a, b in order)]
            best = max(len(actual(order, w)) for w in extensions)
            winners = {w for w in extensions if len(actual(order, w)) == best}
            sets = {actual(order, w) for w in winners}
            ranked = sorted(sets, key=lambda s: flags(n, s))
            answers = []
            for pad, (k, tape) in zip((0, 2*n+5), presentations(n, covers, rng), strict=True):
                graph = oriented(n, order, k, tape)
                assert graph == covers
                lists = indices(n, order, graph, best, pad, stats)
                assert lists[0] in winners and set(lists) <= winners
                assert len(lists) == len(set(lists))
                assert [actual(order, w) for w in lists] == ranked
                answers.append(lists)
            assert answers[0] == answers[1]
            stats["orders"] += 1
            stats["optimal extensions"] += len(winners)
            stats["representatives"] += len(ranked)
            stats["strict gaps"] += len(winners) > len(ranked)
            if n == 5 and not order:
                assert len(winners) == 120 and len(ranked) == 1 and best == 0
    assert stats["orders"] == 600 and stats["strict gaps"] > 0
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
