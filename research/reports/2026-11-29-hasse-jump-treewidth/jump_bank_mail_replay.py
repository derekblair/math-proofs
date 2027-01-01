"""Finite checks of width-zero output lengths and binary counting transcripts."""

from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial


def measure(x):
    """Return (code size, tree depth) for a leaf, pair or cons list."""
    if isinstance(x, tuple):
        a, b = map(measure, x)
        return a[0]+b[0]+1, max(a[1], b[1])+1
    if isinstance(x, list):
        size, depth = 1, 0
        for entry in reversed(x):
            s, d = measure(entry)
            size, depth = size+s+1, max(depth, d)+1
        return size, depth
    return int(x)+1, 0


def order(n, arcs):
    return n, [[(i, j) in arcs for j in range(n)] for i in range(n)]


def antichains():
    # Supply a width-zero tape for every possible root of size at most one.
    # These are representative witnesses, independent of first-match order.
    cells = failures = 0
    for n in range(9):
        assert measure(order(n, set())) == (2*n*n+3*n+3, 2*n+1)
        bank = []
        for key in product(range(3), repeat=n):
            inside, root = ([i for i, k in enumerate(key) if k == t] for t in (0, 1))
            if len(root) > 1:
                bank.append([])
                continue
            tape = [(True, root)]
            for v in inside:
                tape.extend([(True, [v]), (False, root)])
            # Count the connected components of each vertex's occurrence set.
            stack, starts = [], []
            for leaf, bag in tape:
                assert len(bag) <= 1
                if not leaf:
                    for child in (stack.pop(), stack.pop()):
                        starts.extend(set(child) - set(bag))
                stack.append(bag)
            assert stack == [root] and sorted(starts) == inside
            assert len(tape) == 2*len(inside)+1
            bank.append(tape)
        size, depth = measure(bank)
        assert len(bank) == 3**n <= depth <= size
        assert len(bank)-bank.count([]) == (n+2)*2**n//2
        cells += len(bank)
        failures += bank.count([])
    print("width-zero orders", 9, "cells", cells, "failures", failures)

    # Sample the depth inequality with concrete literal budgets, machine
    # factors and polynomial times. Above n=8 only lengths are evaluated.
    crossings = []
    for a, c, h, e in product((0, 4096), (1, 13), (1, 123), (0, 1, 3, 10)):
        def exceeds(n):
            return 3**n > measure(order(n, set()))[0] + a + c*(h*(n+1)**e+1)

        n = next(i for i in range(100) if exceeds(i))
        assert n > 0 and not exceeds(n-1) and all(exceeds(i) for i in range(n, n+9))
        crossings.append(n)
    print("sample depth bounds", len(crossings), "first crossings", min(crossings), max(crossings))


def optimum(n, arcs):
    """Count optimal extensions of the lift directly by adding minimal vertices."""
    pred = [sum(1 << i for i, j in arcs if j == v) for v in range(n)]

    @lru_cache(None)
    def visit(used, last):
        if used == (1 << n)-1:
            return 0, 1
        best, count = n+1, 0
        for v in range(n):
            if used >> v & 1 or pred[v] & ~used:
                continue
            score, ways = visit(used | (1 << v), v)
            score += last >= 0 and (last, v) not in arcs
            if score < best:
                best, count = score, 0
            if score == best:
                count += ways
        return best, count

    answer = visit(0, -1)
    visit.cache_clear()
    return answer


def questions(n):
    pairs = list(combinations(range(n), 2))
    for mask in product((False, True), repeat=len(pairs)):
        rel = {p for p, keep in zip(pairs, mask) if keep}
        paths = {(i, k) for i, j in rel for v, k in rel if v == j}
        if not paths <= rel:
            continue
        covers = rel - paths
        arcs = {(2*i, 2*i+1) for i in range(n)} | {(2*i, 2*j+1) for i, j in covers}
        # Delete both copies of every cover source, leaving only private edges.
        deleted = sorted({2*i+b for i, _ in covers for b in (0, 1)})
        assert all(j == i+1 or i in deleted for i, j in arcs)
        jumps, count = optimum(2*n, arcs)
        assert jumps == max(n-1, 0)
        # Every packed source extension realizes the optimum. Equality of
        # counts also excludes any optimal extensions without private pairs.
        packed = 0
        for p in permutations(range(n)):
            if all(p.index(i) < p.index(j) for i, j in rel):
                word = [2*i+b for i in p for b in (0, 1)]
                assert all(word.index(i) < word.index(j) for i, j in arcs)
                assert sum(e not in arcs for e in zip(word, word[1:])) == jumps
                packed += 1
        assert count == packed
        yield (order(2*n, arcs), (deleted, jumps)), count


def binary(a):
    digits = [(a >> i) & 1 for i in range(a.bit_length())]
    value = 0
    for d in reversed(digits):
        value = 2*value+d
    assert value == a and (not digits or digits[-1] == 1)
    return digits


def transcripts():
    # The caller saves the tag. Only the promised instance goes to the counter.
    def key(y):
        (n, matrix), (deleted, jumps) = y
        return n, tuple(map(tuple, matrix)), tuple(deleted), jumps

    answers, qs = {}, []
    for n in range(6):
        for y, a in questions(n):
            answers[key(y)] = a
            qs.append((len(qs) % 17, y))
    assert len(answers) == len(qs) == 408
    batches = [[], qs[:1], qs, qs[::-1]+qs+[qs[-1]]]
    occurrences = requests = replies = 0
    for batch in batches:
        mail = []
        for q in batch:
            _, y = q
            n = y[0][0]
            digits = binary(answers[key(y)])
            assert measure(y[0])[0] >= 2*n*n+3
            assert measure(digits)[0]+1 <= measure(q)[0]
            mail.append((q, digits))
        assert [q for q, _ in mail] == batch
        assert measure(mail)[0] <= 2*measure(batch)[0]
        occurrences += len(mail)
        requests += measure(batch)[0]
        replies += measure(mail)[0]
    print("lifts", len(qs), "batches", len(batches), "occurrences", occurrences,
          "question sizes", requests, "mail sizes", replies)

    # Arithmetic controls only. The all-ones word need not be a genuine count.
    k = tests = 0
    for n in range(65):
        assert factorial(n) <= 2**k and 2*k <= n*n
        for a in (0, factorial(n), 2**k-1, 2**k, 2**(k+1)-1):
            word = binary(a)
            assert measure(word)[0]+1 <= 3*k+5 <= measure(order(n, set()))[0]+2
            tests += 1
        k += n
    print("factorial and digit controls", tests)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    antichains()
    transcripts()
