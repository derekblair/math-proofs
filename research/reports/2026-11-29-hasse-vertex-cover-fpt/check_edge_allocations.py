"""Minimum total binary residue width under the pre-batch bounds.

The model admits arbitrary early and steady negative counts and four
short inspection sums subject only to the inequalities below. Its other
solutions need not be realizable by any determinant or machine.
"""
from functools import lru_cache
from hashlib import sha256
from math import comb

from check_edge_windows import GRID_BITS, grid_decode

TARGET = (319706316430859650156, 319706326990010300323,
          319706337549161104112, 319706348108312103984)
POINTS = 60555268
VISITS = 26025
EARLY = 20*VISITS
LOW, HIGH = VISITS, 321*VISITS
WIDTH = tuple(666108475+11*i for i in range(4))
STEADY = tuple(w*(POINTS+i-20) for i, w in enumerate(WIDTH))


def validate(values, early, steady):
    """Check a witness directly, independently of the search intervals."""
    assert len(values) == 4 and 0 <= early <= EARLY and 0 <= steady <= VISITS
    short = [v-(666108475+11*i)*(early+(POINTS+i-20)*steady)
             for i, v in enumerate(values)]
    assert POINTS*LOW <= short[0] <= POINTS*HIGH
    assert all(LOW <= b-a <= HIGH for a, b in zip(short, short[1:]))


def agrees(values, widths):
    return all((x-y) % (1 << k) == 0 for x, y, k in zip(values, TARGET, widths, strict=True))


def lifts(lo, hi, residue, bits):
    step = 1 << bits
    return range(lo+(residue-lo) % step, hi+1, step)


@lru_cache(None)
def possible(i, j, bits):
    """The two widest observations give a cheap filter on steady counts."""
    assert i < j
    n = j-i
    return [s for s in range(VISITS+1)
            if lifts(n*LOW, n*(HIGH+11*EARLY),
                     TARGET[j]-TARGET[i]-(STEADY[j]-STEADY[i])*s, bits)]


def alternative(widths, *, exhaustive=False):
    """Lift the widest observation, then its neighbors in both directions.

    For fixed steady count, every lift restricts the early count to a
    closed integer interval. The first sum and three adjacent increments
    suffice to test a leaf. Return one feasible distinct tuple, if any.
    """
    pivot, other, *_ = sorted(range(4), key=lambda i: -widths[i])
    order = [*range(pivot, -1, -1), *range(pivot+1, 4)]
    values = [0]*4

    def extend(depth, lo, hi, steady):
        if depth == 4:
            if tuple(values) != TARGET:
                return tuple(values), lo, steady
            return None
        i = order[depth]
        if depth == 0:
            base = STEADY[i]*steady
            scale, size, sign = WIDTH[i], POINTS+i, 1
        else:
            sign = 1 if i > pivot else -1
            j = i-sign
            base = values[j]+(STEADY[i]-STEADY[j])*steady
            scale, size = 11, 1
        # sign*(value-base) = scale*early + a short charge.
        a, b = scale*lo+size*LOW, scale*hi+size*HIGH
        for diff in lifts(a, b, sign*(TARGET[i]-base), widths[i]):
            values[i] = base+sign*diff
            lower = max(lo, (diff-size*HIGH+scale-1)//scale)
            upper = min(hi, (diff-size*LOW)//scale)
            if i == 0 and depth:
                initial = values[0]-STEADY[0]*steady
                lower = max(lower, (initial-POINTS*HIGH+WIDTH[0]-1)//WIDTH[0])
                upper = min(upper, (initial-POINTS*LOW)//WIDTH[0])
            if lower <= upper:
                found = extend(depth+1, lower, upper, steady)
                if found:
                    return found
        return None

    i, j = sorted((pivot, other))
    candidates = range(VISITS+1) if exhaustive else possible(i, j, widths[other])
    for steady in candidates:
        found = extend(0, 0, EARLY, steady)
        if found:
            return found
    return None


def allocations(n):
    for a in range(n+1):
        for b in range(n-a+1):
            for c in range(n-a-b+1):
                yield a, b, c, n-a-b-c


def classify(n, witnesses):
    """Test every split of n bits. A witness can rule out many splits."""
    count = 0
    unique = []
    for widths in allocations(n):
        count += 1
        if any(agrees(values, widths) for values, _, _ in witnesses):
            continue
        witness = alternative(widths)
        if witness is None:
            unique.append(widths)
            continue
        validate(*witness)
        assert witness[0] != TARGET and agrees(witness[0], widths)
        witnesses.append(witness)
    assert count == comb(n+3, 3) and len(set(witnesses)) == len(witnesses)
    return count, unique


def check():
    if not __debug__:
        raise RuntimeError("enable assertions")
    validate(TARGET, 159595, 7926)
    assert sum(GRID_BITS) == 133
    residues = [v % (1 << k) for v, k in zip(TARGET, GRID_BITS, strict=True)]
    assert tuple(grid_decode(residues)[0]) == TARGET and alternative(GRID_BITS) is None

    # Reuse witnesses for smaller widths. Each is checked directly when
    # inserted. Every allocation is matched by actual congruences.
    n = sum(GRID_BITS)-1
    witnesses = []
    for i, bits in enumerate((22, 21, 21, 22)):
        widths = [n]*4
        widths[i] = bits
        witnesses.append(alternative(widths))
    witnesses.append(alternative((48,)*4))
    for witness in witnesses:
        validate(*witness)
        assert witness[0] != TARGET
    count, unique = classify(n, witnesses)
    assert not unique
    print("Unique inspection tuple at", GRID_BITS, "using", n+1, "bits")
    print("Ambiguous allocations at", n, "bits", count, "distinct witnesses", len(witnesses))
    print("Witness SHA-256", sha256(repr(witnesses).encode("ascii")).hexdigest())

    count, unique = classify(n+1, witnesses)
    assert len(unique) == 34 and sum(max(w) <= 64 for w in unique) == 32
    assert {w for w in unique if max(w) <= 49} == {GRID_BITS, GRID_BITS[::-1]}
    # Recheck every claim of uniqueness with no two-coordinate filter.
    for widths in unique:
        assert alternative(widths, exhaustive=True) is None, widths
    print("At", n+1, "bits", count, "allocations,", count-len(unique), "ambiguous")
    print("Isolating allocations", len(unique), "with", sum(max(w) <= 64 for w in unique),
          "fitting four 64-bit words")
    print("Smallest maximum width", min(map(max, unique)), "at", GRID_BITS, "and", GRID_BITS[::-1])
    print("Allocation SHA-256", sha256(repr(unique).encode("ascii")).hexdigest())


if __name__ == "__main__":
    check()
