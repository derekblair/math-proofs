"""Independently check the inventories in §43, before any graph search."""
from collections import Counter
from itertools import combinations, permutations


MARKS = range(6)
PAIRS = tuple(map(frozenset, combinations(MARKS, 2)))


def enumerate_inventories(w):
    """Generate all distinct pair families with at most one triple.

    The singleton vector is determined by its deficit. A family is kept
    if the row lengths fit and the marks on a triple satisfy the local
    independence test with their own singleton groups.
    """
    long = set(MARKS) - {w}
    for small in (None, *MARKS):
        private = tuple(4 - (i == small) for i in MARKS)
        spare = 34 - sum(private)
        for triple in (frozenset(), *map(frozenset, combinations(long, 3))):
            n_pairs = spare - bool(triple)
            if not 44 <= sum(private) + 2 * n_pairs + len(triple) <= 45:
                continue
            for pairs in combinations(PAIRS, n_pairs):
                if private[w] + sum(w in p for p in pairs) != 5:
                    continue
                lengths = Counter(i for p in pairs for i in p)
                lengths.update(triple)
                if not all(7 <= private[i] + lengths[i] <= 8 for i in long):
                    continue
                # Inside the triple the vertices containing i share a mark.
                if any(private[i] + 1 + sum(i in p and p <= triple for p in pairs) > 6
                       for i in triple):
                    continue
                yield small, frozenset(pairs), triple


def patterns(w):
    """Construct each row of the paper's table directly."""
    long = set(MARKS) - {w}
    base = frozenset(p for p in PAIRS if w not in p)
    for a in long:
        wa = frozenset((w, a))
        yield "complete", (a, base | {wa}, frozenset())
        for b, c in combinations(long - {a}, 2):
            triple = frozenset((a, b, c))
            retained = frozenset(p for p in base if not (a in p and p <= triple))
            yield "triple", (None, retained | {wa}, triple)
    for a, b in permutations(long, 2):
        retained = base - {frozenset((a, b))}
        wa, wb = frozenset((w, a)), frozenset((w, b))
        yield "missing", (None, retained | {wa}, frozenset())
        if a < b:
            yield "fork", (w, retained | {wa, wb}, frozenset())


def main():
    expected = Counter(missing=20, fork=10, complete=5, triple=30)
    for w in MARKS:
        table = list(patterns(w))
        inventories = {record for _, record in table}
        assert len(inventories) == len(table)
        assert Counter(name for name, _ in table) == expected
        assert set(enumerate_inventories(w)) == inventories
        print("short mark", w, "inventories", len(table), dict(expected))


if __name__ == "__main__":
    main()
