"""Replay sparse signed score generation against literal relation scores."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product

from jump_binary_index_replay import encode, scan, value
from jump_prefix_replay import extensions
from jump_prefix_template_replay import list_bound
from jump_required_subsets_signed_replay import cover_reduction


ZERO = ((), ())


@lru_cache(maxsize=8192)
def add(a, b):
    result, _ = scan(a, b)
    assert len(result) == max(len(a), len(b)) + 1
    assert value(result) == value(a) + value(b)
    return result


def decode(pair):
    return value(pair[0]) - value(pair[1])


@lru_cache(maxsize=8192)
def equal(x, y):
    a, b = add(x[0], y[1]), add(y[0], x[1])
    result = scan(a, b)[1] and scan(b, a)[1]
    assert result == (decode(x) == decode(y))
    return result


def read(weights, i, j):
    signs, magnitudes = weights
    neg = i < len(signs) and j < len(signs[i]) and signs[i][j]
    mag = magnitudes[i][j] if i < len(magnitudes) and j < len(magnitudes[i]) else ()
    return ((), mag) if neg else (mag, ())


def padded(matrix):
    signs = [[z < 0 or (z == 0 and (i+j) % 2 == 0) for j, z in enumerate(row)]
             for i, row in enumerate(matrix)]
    mags = [[encode(abs(z), abs(z).bit_length() + (i+2*j) % 4) for j, z in enumerate(row)]
            for i, row in enumerate(matrix)]
    return signs, mags


def mask(weights, edges):
    signs, mags = weights
    return signs, [[w if (i, j) in edges else () for j, w in enumerate(row)]
                   for i, row in enumerate(mags)]


def step(options, previous, stats):
    candidates = [(add(p, r), add(q, s)) for p, q in options for r, s in previous]
    kept = []
    for x in reversed(candidates):
        if not any(equal(x, y) for y in kept):
            kept.append(x)
    kept.reverse()
    # Check exact representatives and their order, including unequal encodings of zero.
    last = {decode(x): i for i, x in enumerate(candidates)}
    assert kept == [candidates[i] for i in sorted(last.values())]
    stats["candidates"] += len(candidates)
    stats["discarded"] += len(candidates) - len(kept)
    stats["cancellations"] += sum(value(p) == value(q) > 0 for p, q in candidates)
    return kept


def replay(matrix, weights, stats, covers=None, powers=False):
    n = len(matrix)
    table = [[read(weights, i, j) for j in range(n)] for i in range(n)]
    assert [[decode(x) for x in row] for row in table] == matrix
    width = max((len(w) for row in table for x in row for w in x), default=0)
    sums, support = [ZERO], {0}
    choices = []
    sizes = [5]  # The list containing the single pair of empty words.
    for i in reversed(range(n)):
        sums = step([ZERO, *table[i]], sums, stats)
        actual = {decode(x) for x in sums}
        assert support <= actual and len(actual) == len(sums)
        if powers:
            # At each diagonal position one may independently take its power of two.
            expected = set(range(0, 1 << n, 1 << i))
        else:
            choices.append([0] + [z for j, z in enumerate(matrix[i])
                                  if covers is None or (i, j) in covers])
            expected = set()
            for relation in product(*choices):
                expected.add(sum(relation))
                stats["relations incl. partial"] += 1
        assert actual == expected, (matrix, i, actual, expected)
        support = actual
        limbs = [w for pair in sums for w in pair]
        longest = max(map(len, limbs))
        assert longest <= width + n - i
        stats["max limb bits"] = max(stats["max limb bits"], longest)
        # Each bit contributes 1 + bit, each list cons and pair contributes one.
        sizes.append(1 + 2*len(sums) + sum(1 + 2*len(w) + sum(w) for w in limbs))
        assert sizes[-1] <= list_bound(len(sums), 6*(width+n-i) + 3)
    assert max(sizes) <= list_bound(len(support), 6*(width+n) + 3)
    stats["prefixes incl. empty"] += n+1
    stats["matrices"] += 1
    stats["max support"] = max(stats["max support"], len(support))
    stats["max list size"] = max(stats["max list size"], max(sizes))
    return support


def exhaustive():
    stats = Counter()
    for n in range(4):
        for entries in product((-1, 0, 1), repeat=n*n):
            matrix = [list(entries[i*n:(i+1)*n]) for i in range(n)]
            replay(matrix, padded(matrix), stats)
    assert stats["cancellations"] and stats["discarded"]
    print("ternary", dict(sorted(stats.items())))


def cover_cases():
    raw, filtered = Counter(), Counter()
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        orders = {cover_reduction(n, [e for e, b in zip(pairs, bits) if b])
                  for bits in product((False, True), repeat=len(pairs))}
        inputs = []
        for pattern in ((0,), (1,), (-3, 0, 1), (2**101, -2**101, 2**107+1)):
            matrix = [[pattern[(i+2*j) % len(pattern)] for j in range(n)] for i in range(n)]
            weights = padded(matrix)
            inputs.append((matrix, weights, replay(matrix, weights, raw)))
        for edges in sorted(orders):
            filtered["orders"] += 1
            feasible = {tuple(e for e, on in zip(edges, bits) if on)
                        for bumps in extensions(n, edges)
                        for bits in product(*((False, True) if b else (False,) for b in bumps))}
            for matrix, weights, full in inputs:
                restricted = [[z if (i, j) in edges else 0 for j, z in enumerate(row)]
                              for i, row in enumerate(matrix)]
                masked = mask(weights, edges)
                support = replay(restricted, masked, filtered, covers=edges)
                assert support <= full
                before = {s: sum(matrix[i][j] for i, j in s) for s in feasible}
                after = {s: sum(decode(read(masked, i, j)) for i, j in s) for s in feasible}
                assert before == after and set(after.values()) <= support
                filtered["feasible subsets"] += len(feasible)
                filtered["strict reductions"] += support < full
                filtered["extra bins"] += len(support - set(after.values()))
    assert filtered["strict reductions"] and filtered["extra bins"]
    print("raw", dict(sorted(raw.items())))
    print("covers", dict(sorted(filtered.items())))


def special_cases():
    stats = Counter()
    big = 2**101
    # Missing signs, magnitudes, rows and columns, including signed padded zero.
    ragged = ([[True, True], [], [False, True, True]],
              [[encode(0, 5), encode(big, 109)], [encode(1), encode(big, 105), encode(0)]])
    support = replay([[0, -big, 0], [1, big, 0], [0, 0, 0]], ragged, stats)
    assert support == {-big, 1-big, 0, 1, big}
    n = 8
    diagonal = [[1 << i if i == j else 0 for j in range(n)] for i in range(n)]
    weights = [], padded(diagonal)[1]
    full = replay(diagonal, weights, stats, powers=True)
    empty = replay([[0]*n for _ in range(n)], mask(weights, ()), stats, covers=())
    assert len(full) == 2**n and empty == {0}
    print("ragged support", len(support), "antichain", len(full), "to", len(empty))
    print("special", dict(sorted(stats.items())))


if __name__ == "__main__":
    exhaustive()
    cover_cases()
    special_cases()
