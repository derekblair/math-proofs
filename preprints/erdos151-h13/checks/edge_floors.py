"""Independent arithmetic and finite checks for §§47–57. Run with assertions enabled."""

from itertools import combinations, permutations, product


def deletion_counts():
    # The list starts at the least admissible degree and ends at k.
    # Its entries are the §22 edge floors on n - d - 1 vertices.
    cases = [
        (34, 8, 118, 12, 154, 26, 69, 22, [97, 86, 77, 69, 61]),
        (26, 7, 69, 8, 96, 20, 42, 6, [66, 57, 49, 42, 36, 30]),
        (27, 7, 77, 10, 98, 20, 42, 14, [66, 57, 49, 42, 36]),
        (20, 6, 42, 6, 60, 15, 25, 12, [31, 25, 20, 15]),
        (15, 5, 25, 2, 44, 11, 15, 5, [26, 20, 15, 10, 7]),
    ]
    for n, k, edges, a, b, q, e, count, floors in cases:
        for d, floor in enumerate(floors, k + 1 - len(floors)):
            credit = n - d - 1 == q and floor == e
            assert 2 * (floor + d * d + credit) >= a * d + b
        assert n * b - (n - a) * 2 * edges == 2 * count
    gaps = [2 * (e + d * d) - 11 * d - 161
            for d, e in enumerate([97, 86, 78, 70, 61], 4)]
    assert gaps == [21, 6, 1, 0, 1] and 34 * 161 == 23 * 238
    print("Exact deletion counts", [row[7] for row in cases], "regularity gaps", gaps)


def graph(n, edges):
    rows = [0] * n
    for x, y in edges:
        assert x != y and not rows[x] & (1 << y)
        rows[x] |= 1 << y
        rows[y] |= 1 << x
    return rows


def triangle_free(rows):
    return all(not rows[x] & rows[y] for x, y in combinations(range(len(rows)), 2)
               if rows[x] & (1 << y))


def independent(rows, pool, need):
    if need == 0:
        return True
    while pool.bit_count() >= need:
        bit = pool & -pool
        pool ^= bit
        if independent(rows, pool & ~rows[bit.bit_length() - 1], need - 1):
            return True
    return False


def three_groups():
    # Relabel along two of the matchings. Only the third can vary.
    fixed = [(i, i + 4) for i in range(8)]
    passed = 0
    for perm in permutations(range(4)):
        rows = graph(12, fixed + [(i + 8, perm[i]) for i in range(4)])
        if triangle_free(rows):
            passed += 1
            assert independent(rows, (1 << 12) - 1, 6)
    assert passed == 9
    print("Triangle-free triples with independent six", passed)


def cross_edges():
    # Two slots for the last member of each cluster, one for each other member.
    # Generate all simple bipartite completions with these degrees.
    choices = [list(combinations(range(6), d)) for d in (1, 1, 2)]
    for row in product(*(choices * 2)):
        columns = [sum(j in mask for mask in row) for j in range(6)]
        if columns == [1, 1, 2, 1, 1, 2]:
            yield [(8 + i, 14 + j) for i, mask in enumerate(row) for j in mask]


def two_squares():
    # High and middle squares on 0..3 and 4..7. The two sides have
    # clusters 8..10, 11..13 and 14..16, 17..19. Each side's first
    # two matching edges meet the first and second opposite middle pairs.
    fixed = [(s + i, s + j) for s in (0, 4) for i in (0, 1) for j in (2, 3)]
    fixed += [(i, 8 + 3 * i + j) for i in range(4) for j in range(3)]
    fixed += [(s + j, s + j + 3) for s in (8, 14) for j in range(3)]
    completions = list(cross_edges())
    examined = clean = 0
    for orientation in product((0, 1), repeat=4):
        contacts = [(4 + 2 * j + (t ^ orientation[2 * s + j]), 8 + 6 * s + 3 * t + j)
                    for s, j, t in product((0, 1), repeat=3)]
        for extra in completions:
            rows = graph(20, fixed + contacts + extra)
            assert [r.bit_count() for r in rows] == [5] * 4 + [4] * 16
            examined += 1
            if triangle_free(rows):
                clean += 1
                assert independent(rows, (1 << 20) - 1, 7)
    assert (examined, clean) == (34752, 8704)
    print("Two-square completions", examined, "triangle-free with independent seven", clean)


def long_rows():
    counts = {(t, p, s) for t in range(2, 7) for p in range(26 - t, 25)
              for s in range(36, 43 - t) if s + 2 * t + p >= 68}
    old = {(t, p, s) for t, p, s in counts
           if not (t == 4 and s == 36 or t == 5 and p == 24 or t >= 6 and p + t > 28)}
    new = {(t, p, s) for t, p, s in old
           if not (t == 5 and p == 23 and s == 36 or t == 6 and p > 21)}
    assert (len(counts), len(old), len(new)) == (22, 17, 15)
    print("Counts at 132 edges", sorted(new))


if __name__ == "__main__":
    deletion_counts()
    three_groups()
    two_squares()
    long_rows()
