"""Finite checks of the proposed 3-SAT to thin Hitting Set reduction."""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb


def sizes(n):
    b = 1
    while n >= b * 4**b:
        b += 1
    return b, 4**b


def shades(q, a, z):
    cuts = []
    for _ in range(a):
        z, digit = divmod(z, q + 1)
        cuts.append(digit)
    return tuple(sum(t <= i for t in cuts) for i in range(q))


def index(values, a):
    q = len(values)
    return sum(sum(v <= t for v in values) * (q + 1)**t for t in range(a))


def table(values, tests):
    q = len(values)
    rows = [(j + 1,) * q for j in range(q)]
    for test in tests:
        rows.append(tuple(test[v] if v < len(test) and test[v] <= q else 0 for v in values))
    return rows


def hits(word, rows):
    return all(any(d == j + 1 for d, j in zip(row, word)) for row in rows)


def raw_profiles():
    checked = 0
    for q in range(4):
        for a in range(3):
            patterns = list(product(range(q + 2), repeat=a + 1)) + [()]
            direct, grid = set(), set()
            for v in product(range(a + 1), repeat=q):
                assert shades(q, a, index(v, a)) == tuple(sorted(v))
                direct.add(tuple(any(vj < len(t) and t[vj] == j + 1
                                     for j, vj in enumerate(v)) for t in patterns))
            for z in range((q + 1)**a):
                rows = table(shades(q, a, z), patterns)
                for word in product(range(q), repeat=q):
                    checked += 1
                    if hits(word, rows[:q]):
                        grid.add(tuple(hits(word, [r]) for r in rows[q:]))
            assert grid == direct
    # Losing a compulsory set lets two rows claim block zero at opposite values.
    conflict = table((0, 1), [(1, 0), (0, 1)])
    assert hits((0, 0), conflict[2:])
    assert not any(hits(w, conflict) for w in product(range(2), repeat=2))
    return checked


def link(j, c, h, v):
    u, r = divmod(v, 3)
    if (r == 0 and u != h) or (r == c and u == h):
        return 3 * j + r + 1
    return 0


def sync(j, a):
    return [tuple(link(j, c, h, v) for v in range(a + 1))
            for c in range(3) for h in range(a + 1)]


def request(n, b, clause, v):
    u, c = divmod(v, 3)
    i, sign = clause[c] if c < len(clause) else (0, 2)
    if i < n and ((u >> (i % b)) & 1) == sign:
        return 3 * (i // b) + c + 1
    return 0


def consistent_triples(j, a):
    tests = sync(j, a)
    for triple in product(range(a + 1), repeat=3):
        if all(any(t[v] == 3 * j + r + 1 for r, v in enumerate(triple)) for t in tests):
            yield triple


def triple_checks():
    count = 0
    for b in range(1, 5):
        a = 3 * 2**b - 1
        for j in (0, 7):
            legal = set(consistent_triples(j, a))
            assert legal == {(3 * u, 3 * u + 1, 3 * u + 2) for u in range(2**b)}
            count += (a + 1)**3
    # At different positions, x and its negation can win on inconsistent words.
    t = ((0, 1),)
    s = ((1, 1), (0, 0))
    rows = table((3, 1, 2), [tuple(request(1, 1, clause, v) for v in range(6))
                             for clause in [t, s]])
    assert hits((0, 1, 2), rows)
    assert not hits((0, 1, 2), table((3, 1, 2), sync(0, 5)))
    return count


def formula_checks():
    # For 0..3 declared variables the actual construction has 12 columns.
    # Evaluate every cut word once. A multiset can be arranged by a permutation
    # iff it matches a concatenation of legal triples. Each link touches only
    # its own triple. Obtain the triples by exhaustively testing their entries.
    b, g = sizes(3)
    q, a = 3 * g, 3 * 2**b - 1
    hist = Counter(shades(q, a, z) for z in range((q + 1)**a))
    assert len(hist) == comb(q + a, a)
    layouts = []
    for blocks in product(*(consistent_triples(j, a) for j in range(g))):
        values = sum(blocks, ())
        profile = tuple(sorted(values))
        assert profile in hist
        unused = list(range(q))
        word = []
        for v in profile:
            j = next(i for i in unused if values[i] == v)
            word.append(j)
            unused.remove(j)
        assert hits(word, table(profile, sum((sync(j, a) for j in range(g)), [])))
        layouts.append((profile, word))
    cases = yes = 0
    for n in range(4):
        assert sizes(n) == (b, g)
        literals = list(product(range(n), range(2))) + [(n, 0), (0, 2)]
        clauses = [t for k in range(4) for t in product(literals, repeat=k)]
        clauses.append(((n, 0), (n, 1), (0, 2), (0, 0)))
        direct = [0] * len(clauses)
        grid = [0] * len(clauses)
        for k, clause in enumerate(clauses):
            for f in range(2**n):
                if any(i < n and (f >> i) & 1 == s for i, s in clause[:3]):
                    direct[k] |= 1 << f
            test = tuple(request(n, b, clause, v) for v in range(a + 1))
            for r, (profile, word) in enumerate(layouts):
                if hits(word, table(profile, [test])):
                    grid[k] |= 1 << r
        for k in range(3):
            for indices in combinations_with_replacement(range(len(clauses)), k):
                want, got = (1 << 2**n) - 1, (1 << len(layouts)) - 1
                for i in indices:
                    want &= direct[i]
                    got &= grid[i]
                assert bool(want) == bool(got), (n, indices)
                cases += 1
                yes += bool(got)
    return sum(hist.values()), len(hist), len(layouts), cases, yes


def boundary_checks():
    for n in range(4097):
        b, g = sizes(n)
        assert b == sum(k <= (n >> (2 * k)) for k in range(n + 1))
        q, a = 3*g, 3*2**b - 1
        assert n < b*g <= 8*(n+1)
        assert q+2 <= 2**(4*b)
        assert not n or ((q+2).bit_length() - 1)*(q+1) <= 256*n
        assert (q+1)**a <= 2**(12*b*2**b)
    # Larger block lengths, clauses crossing boundaries and a partial final block.
    total = 0
    for n in (4, 5, 31, 32, 33, 191, 192, 193):
        b, g = sizes(n)
        for f in (0, (1 << n) - 1, (1 << n)//3):
            vals = tuple(3*((f >> (j*b)) % (1 << b)) + c for j in range(g) for c in range(3))
            a = 3*2**b - 1
            assert shades(3*g, a, index(vals, a)) == tuple(sorted(vals))
            for i, s, c in product(range(n), range(2), range(3)):
                clause = ((n, 0),) * c + ((i, s),)
                j = 3*(i//b) + c
                assert (request(n, b, clause, vals[j]) == j+1) == (((f >> i) & 1) == s)
                total += 1
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("Tiny grid words:", raw_profiles(), flush=True)
    print("Synchronization triples:", triple_checks(), flush=True)
    print("Cut words, multisets, layouts, formulas, yes:", formula_checks(), flush=True)
    print("Boundary literal probes:", boundary_checks())
