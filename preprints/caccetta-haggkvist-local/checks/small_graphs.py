"""Independent finite checks for the local spread note. Python 3, standard library."""

from itertools import combinations, product


def orientations(n):
    """Three states per unordered pair. Keep only orientations without a cyclic triple."""
    pairs = list(combinations(range(n), 2))
    for states in product((0, 1, -1), repeat=len(pairs)):
        out = [set() for _ in range(n)]
        for (i, j), state in zip(pairs, states):
            if state == 1:
                out[i].add(j)
            elif state == -1:
                out[j].add(i)
        if not any(i in out[k] for i in range(n) for j in out[i] for k in out[j]):
            yield out


def check(out):
    n = len(out)
    vertices = range(n)
    a = [len(row) for row in out]
    b = [sum(i in row for row in out) for i in vertices]
    arcs = sum(a)
    delta = min(a)

    # Count the two statistics on unordered vertex sets, without choosing a root.
    singles = transitive = 0
    for triple in combinations(vertices, 3):
        edges = sum(len(out[i].intersection(triple)) for i in triple)
        singles += edges == 1
        transitive += edges == 3

    internal = [[len(out[i] & out[j]) for j in out[i]] for i in vertices]
    minima = [min(row, default=0) for row in internal]
    spread = sum(c - m for row, m in zip(internal, minima) for c in row)
    variance = sum((w - delta) ** 2 for w in b)
    excess = sum((u - delta) * w for u, w in zip(a, b))
    bound = (
        (3 * delta - n + 1) * arcs + singles + 2 * excess
        + variance + delta * (arcs - n * delta)
    )
    slack = sum(u * (u - 1 - 3 * m) for u, m in zip(a, minima))
    assert arcs == sum(b)
    assert transitive == spread + sum(u * m for u, m in zip(a, minima))
    assert 3 * transitive == sum((u + w) ** 2 for u, w in zip(a, b)) - n * arcs + singles
    assert 3 * spread == bound + slack

    if delta > 0:
        assert all(3 * m < u for u, m in zip(a, minima))
        assert bound <= 3 * spread
    if max(a) == delta:
        k = (delta - 1) // 3
        assert 3 * spread >= n * delta * (4 * delta - n - 3 * k) + singles + variance
    return max(a) == delta, delta > 0, 3 * delta >= n


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    expected = [(1, 1, 0, 0), (3, 1, 0, 0), (25, 1, 0, 0), (549, 7, 6, 0), (30535, 145, 774, 0)]
    total = 0
    for n, row in enumerate(expected, 1):
        free = regular = positive = violations = 0
        for out in orientations(n):
            reg, pos, violation = check(out)
            free += 1
            regular += reg
            positive += pos
            violations += violation
        assert (free, regular, positive, violations) == row
        total += free
        print(n, free, regular, positive, violations)
    print(total)


if __name__ == "__main__":
    main()
