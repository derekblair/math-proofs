"""Finite order and readout checks for the four Program queries.

The order comparison includes surjections with repeated occurrences.
Readout tests use synthetic Plan callbacks and integer coefficients.
Graph compilation and Lean dependencies are outside these tests.
"""
from collections import Counter
from itertools import product


def key(mask, occurrence, code):
    """Padded bag positions followed by the occurrence array."""
    active = iter(code)
    bag = [next(active) if present else 0 for present in mask]
    tail = list(active)
    return bag+[tail[i] for i in occurrence]


def orders():
    stats = Counter()
    for b in range(4):
        for mask in product((False, True), repeat=b):
            for e in range(4):
                p = sum(mask)+e
                if p > 4:
                    continue
                for q in range(5):
                    for f in product(range(e), repeat=q):
                        if len(set(f)) != e:
                            continue
                        # Independent lexicographic enumeration. Visit each
                        # pin at its first occurrence, skipping repeats and
                        # blanks. Restore the original code coordinates.
                        slots = list(range(sum(mask)))
                        slots += [sum(mask)+j for j in sorted(range(e), key=f.index)]
                        undo = [slots.index(j) for j in range(p)]
                        by_pin = [tuple(row[j] for j in undo)
                                  for row in product(range(p+1), repeat=p)]
                        codes = set(product(range(p+1), repeat=p))
                        assert len({tuple(key(mask, f, x)) for x in codes}) == len(codes)
                        fixed = {x for x in codes
                                 if all(sum(t < a for t in x) == a for a in x)}
                        for allowed in (codes, fixed, codes-fixed, set()):
                            result = sorted(allowed, key=lambda x: key(mask, f, x))
                            assert result == [x for x in by_pin if x in allowed]
                            assert set(result) == allowed and len(result) == len(allowed)
                            stats.update(lists=1, empty=not result, entries=len(result))
                        stats.update(layouts=1, repeated=q > e, codes=len(codes))
    # Without surjectivity two distinct codes can compare equal.
    assert key((), (0,), (1, 0)) == key((), (0,), (1, 1))
    # A pointwise comparison cannot order even these two live slots.
    x, y = key((1, 1), (), (0, 1)), key((1, 1), (), (1, 0))
    assert x < y and not all(a <= b for a, b in zip(x, y, strict=True))
    assert stats["repeated"] and stats["empty"]
    print("Surjective layouts", stats)


def collect(rows):
    """Right-to-left insertion with equality on both dimensions and row."""
    out = []
    for (n, m, r), w, z in reversed(rows):
        for i, (k, score, value) in enumerate(out):
            if n == k[0] and m == k[1] and r == k[2]:
                best = max(w, score)
                out[i] = k, best, (z if w == best else 0)+(value if score == best else 0)
                break
        else:
            out.append(((n, m, r), w, z))
    assert len({k for k, _, _ in out}) == len(out)
    return out


def unary(rows):
    for k, w, z in rows:
        yield k, w, z
        if k[1]:
            yield (0, 0, 0), w-1, -z


def join(left, right):
    for x, a, u in left:
        for y, b, v in right:
            if x[:2] == y[:2]:
                yield (0, 0, x[2] ^ y[2]), a+b, u*v
                if x[0]:
                    yield (0, 0, 0), a+b, -u*v


def readouts():
    stats = Counter()
    keys = [(0, 0, 0), (0, 0, 1), (1, 0, 0), (0, 1, 0)]
    alphabet = list(product(keys, (-1, 1), (-1, 1)))
    leaves = [xs for n in range(3) for xs in product(alphabet, repeat=n)]
    for left in leaves:
        raw = list(unary(left))
        table = collect(list(unary(collect(left))))
        for right in leaves:
            full = list(join(raw, right))
            compact = collect(list(join(table, collect(right))))
            for root in keys[:2]:
                answers = [(w, z) for k, w, z in compact if k == root]
                hits = [(w, z) for k, w, z in full if k == root]
                if not hits:
                    assert not answers
                    stats["absent"] += 1
                else:
                    best = max(w for w, _ in hits)
                    total = sum(z for w, z in hits if w == best)
                    assert answers == [(best, total)]
                    stats.update(present=1, cancelled=not total, negative=best < 0)
            stats.update(plans=1, histories=len(full))
    assert stats["cancelled"] and stats["negative"] and stats["absent"]
    print("Synthetic signed readouts", stats)


if __name__ == "__main__":
    orders()
    readouts()
