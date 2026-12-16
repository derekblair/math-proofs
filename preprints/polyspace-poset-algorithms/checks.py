"""Independent finite checks for the poset paper, using only the standard library.

Run with python3 -I checks.py. The permutation oracle, including the helper
bases here, deliberately uses exhaustive search. It is only a small test.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def subsets(vertices):
    for size in range(len(vertices) + 1):
        yield from map(frozenset, combinations(vertices, size))


def ideals(vertices, order):
    return (s for s in subsets(vertices)
            if all(u in s or v not in s for u, v in order if u in vertices))


def extensions(vertices, order):
    for word in permutations(vertices):
        if all((v, u) not in order for u, v in combinations(word, 2)):
            yield word


def block_weight(order):
    weights = {frozenset(): Q(1)}
    for s in subsets(range(4)):
        if s:
            cuts = list(ideals(s, order))
            left = sum(weights[i] for i in cuts if i != s)
            right = sum(weights[s - i] for i in cuts if i)
            weights[s] = max(left, right) / (2 ** len(s) - 1)
    return weights[frozenset(range(4))]


def check_rates():
    weights = [block_weight({(0, 1), (2, 3), arc})
               for a, b in product((0, 1), (2, 3)) for arc in ((a, b), (b, a))]
    assert max(weights) == Q(124, 315)
    print("Four-label weights", *weights)
    limit = Q(24889, 10000)
    assert Q(16, 3)**64 * Q(95, 48)**14 < limit**128
    assert Q(5, 2)**64 * Q(24, 25)**7 < limit**64
    # Each row gives the bases of (n, m, x, y, s) in one evaluator's price.
    u = (2, Q(8, 3), Q(31, 35), 1, 1)
    a = (Q(5, 2), Q(24, 25), Q(35, 36), Q(29, 30)*Q(825, 841)*Q(49, 48), Q(48, 49))
    b = (2, Q(3, 2), Q(64, 9), Q(16, 3), 1)
    c = (2, Q(3, 2), Q(8, 3), Q(8, 3), Q(8, 3)**2)
    powers = (620, 18970, 211, 199)
    assert sum(powers) == 20000
    for i, column in enumerate(zip(u, a, b, c)):
        value = prod(base**e for base, e in zip(column, powers))
        assert value < (Q(30893, 12500)**sum(powers) if i == 0 else 1)
    print("Two histogram and five nested-count inequalities passed")


def literal_table(order, core, optional, tag):
    result = Counter()
    for chosen in subsets(optional):
        for word in extensions(core | chosen, order):
            first = word[0] if word and word[0] in core else None
            last = word[-1] if word and (word[-1] in core or word[-1] == tag) else None
            bumps = sum(pair in order for pair in zip(word, word[1:]))
            result[len(chosen), tag in chosen, first, last, bumps] += 1
    return result


def table(order, core, optional, tag):
    """Compute rows by the cut and slot multiplicities, preserving the tag."""
    if len(core) <= 1:
        return literal_table(order, core, optional, tag)
    result = Counter()
    for left in ideals(core, order):
        if len(left) != len(core) // 2:
            continue
        right = core - left
        early = {v for v in optional if all((u, v) not in order for u in right)}
        lhs = table(order, left, early, tag)
        rhs = table(order, right, optional - early, tag)
        for (i, lt, first, u, lb), (r, rt, v, last, rb) in product(lhs, rhs):
            assert v in right
            base = lhs[i, lt, first, u, lb] * rhs[r, rt, v, last, rb]
            bumps = lb + rb + int((u, v) in order)
            result[i+r, lt or rt, first, last, bumps] += base
            vacant = tag in early and not lt
            others = len(early) - i - int(vacant)
            for j in range(1, len(early) - i + 1):
                for tagged in ([False, True] if vacant else [False]):
                    choose = comb(others, j - int(tagged))
                    nonbumps = len(right) + r - 1 - rb
                    for d, e, end in product(range(rb+1), range(nonbumps+1), (0, 1)):
                        h = d + e + end
                        if not 1 <= h <= j:
                            continue
                        ways = base * choose * comb(rb, d) * comb(nonbumps, e)
                        ways *= comb(j-1, h-1)
                        at_end = factorial(j-1) if end and tagged else 0
                        used = lt or rt or tagged
                        result[i+r+j, used, first, tag, bumps-d] += ways * at_end
                        result[i+r+j, used, first, None if end else last, bumps-d] += (
                            ways * (factorial(j) - at_end))
    return +result


def histogram(vertices, order):
    if len(vertices) < 2:
        return Counter({0: 1})

    def endpoints(labels, relation):
        maximal = labels - {u for u, v in relation if u in labels and v in labels}
        for tag in maximal:
            rows = table(relation, labels - maximal, maximal, tag)
            for (k, _, _, last, b), count in rows.items():
                if k == len(maximal) and last == tag:
                    yield tag, b, count

    hist = Counter()
    dual = {(v, u) for u, v in order}
    for left in ideals(vertices, order):
        if len(left) == len(vertices) // 2:
            for (u, i, p), (v, j, q) in product(endpoints(left, order),
                                                endpoints(vertices - left, dual)):
                hist[len(vertices) - 1 - i - j - int((u, v) in order)] += p*q
    return hist


def volume_count(vertices, core, order, pairs):
    """Integrate each core word separately by exact rational arithmetic."""
    singles = (vertices - core) - {v for pair in pairs for v in pair}
    total = Q(0)
    for word in extensions(core, order):
        top = len(word) + 1
        pos = dict(zip(word, range(1, top)))
        lower = {v: max((pos[u] for u in word if (u, v) in order), default=0)
                 for v in vertices - core}
        upper = {v: min((pos[u] for u in word if (v, u) in order), default=top)
                 for v in vertices - core}
        factors = [[(1, (upper[v],)), (-1, (lower[v],))] for v in singles]
        for u, v in pairs:
            a, b, c, d = lower[u], upper[u], lower[v], upper[v]
            terms = [(1, (b, d)), (-1, (a, d)), (1, (a, c))]
            if b > c:
                terms.extend([(-Q(1, 2), (b, b)), (-Q(1, 2), (c, c))])
            else:
                terms.append((-1, (b, c)))
            factors.append(terms)
        for choice in product(*factors):
            indices = [i for _, powers in choice for i in powers]
            if 0 not in indices:
                denom = prod(j + sum(i <= j for i in indices) for j in range(1, top))
                total += Q(prod(sign for sign, _ in choice), denom)
    return factorial(len(vertices)) * total


def orders(vertices):
    """Each natural labelling appears once. Reject relations missing a transitive edge."""
    for edges in subsets(list(combinations(sorted(vertices), 2))):
        if all((x, z) in edges for x, y in edges for v, z in edges if y == v):
            yield edges


def check_words():
    cases = volumes = 0
    for n in range(6):
        vertices = frozenset(range(n))
        for order in orders(vertices):
            cases += 1
            direct = Counter(sum(edge not in order for edge in zip(word, word[1:]))
                             for word in extensions(vertices, order))
            assert histogram(vertices, order) == direct, order
            for core in subsets(vertices):
                rest = vertices - core
                pairs = {(u, v) for u, v in order if u in rest and v in rest}
                if len({v for pair in pairs for v in pair}) != 2 * len(pairs):
                    continue
                assert volume_count(vertices, core, order, pairs) == sum(direct.values())
                volumes += 1
    assert cases == 408
    print(cases, "full histograms and", volumes, "core choices passed")
    # Larger right halves include a bump that extras can destroy.
    core, optional = frozenset(range(4)), frozenset(range(4, 7))
    chain = set(combinations(sorted(core), 2))
    tests = 0
    for deadlines in product(range(5), repeat=3):
        order = chain | {(u, v) for v, stop in enumerate(deadlines, 4) for u in range(stop)}
        for tag in optional:
            assert table(order, core, optional, tag) == literal_table(order, core, optional, tag)
            tests += 1
    print(tests, "seven-label tagged tables passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check_rates()
    check_words()
