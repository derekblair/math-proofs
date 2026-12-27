"""Finite checks for the single-gate weighted-CNF counting reduction."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import prod


def models(n, k, rows):
    return Counter(s for s in combinations(range(n), k)
                   if all(any((i in s) == sign for i, sign in row) for row in rows))


def digits(x, base, w):
    result = []
    for _ in range(w):
        x, d = divmod(x, base)
        result.append(d)
    assert x == 0
    return tuple(result)


def false_at(k, place, literal):
    p, u, lo, hi = place
    i, positive = literal
    if p < k:
        return not positive and i == u
    return positive and (not lo or lo - 1 < i) and (not hi or i < hi - 1)


def padded(k, place):
    p, u, lo, hi = place
    return lo == hi == 0 if p < k else u == 0


def compatible(slot, value, place, k):
    p, u, lo, hi = place
    if p < k:
        return p != slot or u == value
    gap = p - k
    return ((slot + 1 != gap or lo == value + 1)
            and (slot != gap or hi == value + 1))


@cache
def candidates(n, k, w, raw):
    """Enumerate each level before looking at any clauses or assignments."""
    values = range(n + 1)
    options = []
    for p in range(2*k + 1):
        choices = [(p, u, lo, hi) for u, lo, hi in product(values, repeat=3)
                   if (p != k or lo == 0) and (p != 2*k or hi == 0)
                   and (raw or padded(k, (p, u, lo, hi)))]
        options.append(choices)
    return [list(product(*(options[p] for p in digits(j, 2*k+1, w))))
            for j in range((2*k+1)**w)]


def full_cliques(n, k, w, rows, raw=False):
    """Count one vertex per level by intersecting adjacency masks.

    Unpadded certificates are isolated, so we can drop them before
    enumeration. The selection and at least one pattern are mandatory.
    The raw comparison restores the omitted incidences.
    """
    assert all(len(row) <= w and all(0 <= i < n for i, _ in row) for row in rows)
    certs = [[c for c in level
              if not any(all(false_at(k, a, lit) for a, lit in zip(c, row))
                         for row in rows)]
             for level in candidates(n, k, w, raw)]
    if () in rows:
        assert all(not level for level in certs)
        return Counter()
    assert k + 1 + len(certs) == k + 1 + (2*k+1)**w
    slots = list(product(range(k), range(n)))
    masks = {(i, v): [sum(1 << j for j, c in enumerate(level)
                          if all(compatible(i, v, a, k) for a in c)) for level in certs]
             for i, v in slots}
    result = Counter()
    for group in combinations(slots, k):
        if not all(i < j and v < u for (i, v), (j, u) in combinations(group, 2)):
            continue
        # Different certificate levels are completely joined. The sole
        # selector is adjacent to every slot and every surviving certificate.
        live = [(1 << len(level)) - 1 for level in certs]
        for slot in group:
            live = [a & b for a, b in zip(live, masks[slot])]
        count = prod(a.bit_count() for a in live)
        if count:
            result[tuple(v for _, v in group)] += count
    return result


def tiny_matrix(n, k, w, rows, raw):
    """Build the entire numbered graph, including isolated vertices.

    Use the integer descriptor fields and count all cliques by edges,
    without requiring particular levels or specially treating any slot.
    """
    nodes = [(0, i, v) for i, v in product(range(k), range(n))]
    if () not in rows:
        nodes.append((1,))
        limit = (n+1)**w
        for p in range((2*k+1)**w):
            for u, lo, hi in product(range(limit), repeat=3):
                cols = [digits(p, 2*k+1, w)] + [digits(x, n+1, w) for x in (u, lo, hi)]
                places = tuple(zip(*cols))
                if any((i == k and a) or (i == 2*k and b) for i, _, a, b in places):
                    continue
                if any(all(false_at(k, a, lit) for a, lit in zip(places, row)) for row in rows):
                    continue
                nodes.append((2, p, places))

    def edge(a, b):
        if not raw and any(x[0] == 2 and not all(padded(k, p) for p in x[2]) for x in (a, b)):
            return False
        if a[0] == b[0] == 0:
            return a[1] < b[1] and a[2] < b[2]
        if a[0] == b[0] == 2:
            return a[1] != b[1]
        if a[0] == 0 and b[0] == 2:
            return all(compatible(a[1], a[2], p, k) for p in b[2])
        return True

    adj = [sum(1 << j for j in range(i+1, len(nodes)) if edge(a, nodes[j]))
           for i, a in enumerate(nodes)]

    @cache
    def extend(mask, need):
        if not need:
            return 1
        result = 0
        while mask.bit_count() >= need:
            low = mask & -mask
            mask ^= low
            result += extend(mask & adj[low.bit_length()-1], need-1)
        return result

    return extend((1 << len(nodes))-1, k+1+(2*k+1)**w)


def signed_rows():
    count = positive = total = direct = raw_cases = 0
    for n in range(3):
        lits = list(product(range(n), (False, True)))
        for w in (1, 2):
            clauses = [r for d in range(w+1) for r in product(lits, repeat=d)]
            for size in range(3):
                for rows in combinations_with_replacement(clauses, size):
                    for k in range(n+2):
                        want = models(n, k, rows)
                        got = full_cliques(n, k, w, rows)
                        assert got == want, (n, k, w, rows, want, got)
                        count += 1
                        positive += bool(want)
                        total += want.total()
                        if w == 1 or (n < 2 and k <= 1):
                            assert tiny_matrix(n, k, w, rows, False) == want.total()
                            direct += 1
                        if w == 1 and k <= n:
                            raw = full_cliques(n, k, w, rows, True)
                            factor = (n+1)**(3*k+1)
                            assert raw == Counter({s: factor for s in want})
                            assert tiny_matrix(n, k, w, rows, True) == raw.total()
                            raw_cases += 1
    print('signed formulas', count, 'positive', positive, 'models', total,
          'full matrices', direct, 'raw matrices', raw_cases)
    for k in (0, 1):
        print('n=1, empty formula, w=1, k=', k, 'raw and padded',
              *(tiny_matrix(1, k, 1, (), raw) for raw in (True, False)))
    cases = 0
    for n in (1, 2):
        for row in product(product(range(n), (False, True)), repeat=3):
            for k in (0, 1):
                rows = (row, ((0, True), (0, False)))
                assert full_cliques(n, k, 3, rows) == models(n, k, rows)
                cases += 1
    print('width three with a tautology', cases)


def reverse():
    cases = graphs = 0
    for n in range(5):
        for bits in range(1 << (n*n)):
            def edge(i, j):
                return i != j and ((bits >> (i*n+j) | bits >> (j*n+i)) & 1)

            rows = [((i, False), (j, False)) for i, j in product(range(n), repeat=2)
                    if i != j and not edge(i, j)]
            graphs += 1
            for k in range(n+2):
                sets = Counter(s for s in combinations(range(n), k)
                               if all(edge(i, j) for i, j in combinations(s, 2)))
                assert models(n, k, rows) == sets
                cases += 1
    print('directed Boolean matrices', graphs, 'weights', cases)


if __name__ == '__main__':
    assert __debug__
    signed_rows()
    reverse()
