"""Recover the entire slot-conditioned histogram by one exact binary quotient."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import factorial, prod
from random import Random

from jump_orientation_replay import feasible
from jump_required_subsets_signed_replay import cover_reduction, direct
from jump_slot_leaves_replay import coefficient, expansion, three_grids


@cache
def weights(d, base, leading, mask):
    """Clear the common denominator, reducing each product to the word width."""
    def multiply(factors):
        result = 1
        for term in factors:
            result = (result * term) & mask
        return result

    indices = range(d+1)
    x = [(1 + i*base) & mask for i in indices]
    f = [multiply((x[i]-x[j]) & mask for j in indices if i != j) for i in indices]
    squares = [(a*a) & mask for a in f]
    den = multiply(squares)
    row = []
    for i in indices:
        rest = multiply(squares[j] for j in indices if j != i)
        w = (f[i]*rest) & mask
        if not leading:
            w = (w * multiply(-x[j] & mask for j in indices if j != i)) & mask
        row.append(w)
    # Check against the earlier, rational recurrence, independently of any data.
    assert den == base**(2*d*(d+1)) * prod((factorial(i)*factorial(d-i))**2 for i in indices)
    reference = coefficient(x, d if leading else 0)
    for w, c in zip(row, reference, strict=True):
        scaled = c*den
        assert scaled.denominator == 1 and w == scaled.numerator & mask
    return den, row


def quotient(bits, den, num, stats):
    """Decide each high bit first, with room for the entire trial product."""
    assert den > 0
    q = 0
    for i in reversed(range(bits)):
        trial = (2*q+1) << i
        q = 2*q + (trial*den <= num)
        assert (q << i)*den <= num < ((q+1) << i)*den
    assert q*den == num
    stats["quotient bits"] += bits
    return q


def packed(n, u, v, table, stats):
    m = 2*n+1
    base, bits = 1 << m, (n+1)*m
    k = bits + 2*((u+1)**2+(v+1)**2)*(m+u+v+1) + 1
    mask = (1 << k)-1
    du, lead = weights(u, base, True, mask)
    dv, constant = weights(v, base, False, mask)
    den = (du*dv) & mask
    assert den == du*dv and (den << bits) <= mask
    num = 0
    nonzero = False
    for a, left in enumerate(lead):
        row = 0
        for b, right in enumerate(constant):
            hist = table(a, b)
            # Augmented coefficients need not fit in m bits. Evaluate by
            # multiplication and addition instead of concatenating their digits.
            value = 0
            for j in reversed(range(n+a*u+b*v+1)):
                value = ((value*base & mask) + hist[j]) & mask
            assert value == sum(c*base**j for j, c in hist.items()) & mask
            stats["oversized cells"] += max(hist.values()) >= base
            nonzero |= (left*right*value & mask) != 0
            row = (row + (right*value & mask)) & mask
            stats["cells"] += 1
        num = (num + (left*row & mask)) & mask
    q = quotient(bits, den, num, stats)
    result = [(q >> (m*j)) & (base-1) for j in range(n+1)]
    stats["grids"] += 1
    stats["zero numerators"] += num == 0
    stats["cancellations"] += num == 0 and nonzero
    stats["bins"] += n+1
    stats["max width"] = max(stats["max width"], k)
    stats["max denominator bits"] = max(stats["max denominator bits"], den.bit_length())
    stats["max quotient bits"] = max(stats["max quotient bits"], q.bit_length())
    return {j: c for j, c in enumerate(result) if c}


def check(n, edges, requests, stats):
    slots = tuple(product(range(n), (False, True)))
    words = {}
    for subset in feasible(n, edges):
        occupied = {(x, True) for x, _ in subset} | {(y, False) for _, y in subset}
        word = tuple(int(s in occupied) for s in slots)
        assert word not in words
        words[word] = subset

    @cache
    def sample(counts):
        hist = expansion(words, counts)
        size = n+sum(counts)
        if size <= 6:
            # Construct the larger Hasse diagram and count on actual extensions.
            added = set()
            for (x, out), count in zip(slots, counts, strict=True):
                for _ in range(count):
                    y = n+len(added)
                    added.add((x, y) if out else (y, x))
            literal = direct(size, edges | added)
            assert literal == hist
            stats["literal histograms"] += 1
            stats["literal with leaves"] += size > n
            return literal
        stats["expanded histograms"] += 1
        return hist

    for request in requests:
        expected = Counter(len(s) for w, s in words.items() if all(w[i] == b for i, b in request))
        marks = dict(request)
        if any(marks[i] != b for i, b in request):
            assert not expected
            stats["conflicts"] += 1
            continue
        stats["duplicates"] += len(request) > len(marks)
        v = sum(marks.values())
        u = len(marks)-v

        def table(a, b):
            return sample(tuple((a, b)[marks[i]] if i in marks else 0 for i in range(2*n)))

        got = packed(n, u, v, table, stats)
        assert got == expected, (n, edges, request, got, expected)
        # The rational reference takes the marked positions first.
        order = list(marks) + [i for i in range(2*n) if i not in marks]
        inverse = [order.index(i) for i in range(2*n)]
        reference = three_grids(lambda counts: sample(tuple(counts[i] for i in inverse)),
                                n, slots, tuple(marks.values()))
        assert got == reference
    stats["orders"] += 1


def main():
    stats = Counter()
    for n in range(4):
        pairs = tuple(combinations(range(n), 2))
        graphs = {cover_reduction(n, [e for e, b in zip(pairs, bits) if b])
                  for bits in product((0, 1), repeat=len(pairs))}
        for graph in sorted(graphs):
            prefixes = [tuple(enumerate(bits)) for j in range(2*n+1)
                        for bits in product((0, 1), repeat=j)]
            check(n, set(graph), prefixes, stats)
    print("all prefixes through three vertices", dict(sorted(stats.items())))

    rng = Random(19643)
    extra = Counter()
    for n in range(4, 8):
        chain = {(i, i+1) for i in range(n-1)}
        graphs = [chain, set()]
        for _ in range(3):
            edges = [e for e in combinations(range(n), 2) if rng.randrange(2)]
            graphs.append(set(cover_reduction(n, edges)))
        for graph in graphs:
            requests = [(), ((1, 0), (1, 1)), ((2, 1), (1, 1), (2, 1))]
            for bits in ((0,)*(2*n), (1,)*(2*n), (0,) + (1,)*(2*n-2) + (0,)):
                requests.append(tuple(enumerate(bits)))
            for _ in range(6):
                positions = rng.sample(range(2*n), rng.randrange(1, 2*n+1))
                requests.append(tuple((i, rng.randrange(2)) for i in positions))
            check(n, graph, requests, extra)
    assert extra["oversized cells"] and extra["max quotient bits"] > 64
    print("chains, antichains and random orders", dict(sorted(extra.items())))


if __name__ == "__main__":
    main()
