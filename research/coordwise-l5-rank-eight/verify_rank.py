#!/usr/bin/env python3
"""Exact border-rank certificate and exhaustive order-five isotopy control."""
from itertools import combinations, permutations, product


def reduced_squares(n):
    first = tuple(range(n))
    rows = tuple(tuple(p for p in permutations(first) if p[0] == i)
                 for i in first)
    def extend(prefix, masks):
        if len(prefix) == n:
            yield prefix
            return
        for row in rows[len(prefix)]:
            bits = tuple(1 << x for x in row)
            if all(not (m & b) for m, b in zip(masks, bits)):
                yield from extend(prefix + (row,), tuple(m | b for m, b in zip(masks, bits)))
    return set(extend((first,), tuple(1 << i for i in first)))


def reduced_orbit(table):
    n = len(table)
    ret = set()
    for first in table:
        for cols in permutations(range(n)):
            relabel = {first[b]: a for a, b in enumerate(cols)}
            ret.add(tuple(sorted(tuple(relabel[row[b]] for b in cols) for row in table)))
    return ret


def flatten(table, a=4):
    n = len(table)
    assert a == 4
    rows = list(product(range(a), range(n), range(n)))
    cols = list(product(combinations(range(a), 3), range(n), range(n)))
    mat = [[0 for _ in cols] for _ in rows]
    row_index = {r: i for i, r in enumerate(rows)}
    for idx, (triple, b, c) in enumerate(cols):
        for x, y, z in permutations(triple):
            sign = (-1) ** ((x > y) + (x > z) + (y > z))
            target = (x, table[y].index(c), table[z][b])
            mat[row_index[target]][idx] += sign
    return mat


def echelon(a, prime):
    a = [[x % prime for x in row] for row in a]
    i = 0
    pivot_product = 1
    for j in range(len(a[0])):
        k = next((k for k in range(i, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[i], a[k] = a[k], a[i]
        pivot = a[i][j]
        pivot_product = pivot_product * pivot % prime
        inv = pow(pivot, -1, prime)
        for k in range(i + 1, len(a)):
            if a[k][j]:
                f = a[k][j] * inv % prime
                for l in range(j, len(a[k])):
                    a[k][l] = (a[k][l] - f*a[i][l]) % prime
        i += 1
    return i, pivot_product


if __name__ == "__main__":
    L = tuple(tuple(map(int, r)) for r in "01234 10342 24013 32401 43120".split())
    C = tuple(tuple((x+y)%5 for y in range(5)) for x in range(5))
    A, B = reduced_orbit(C), reduced_orbit(L)
    assert len(A) == 6 and len(B) == 50 and not A & B
    assert A | B == reduced_squares(5)

    M = flatten(L)
    assert len(M) == len(M[0]) == 100
    assert echelon(M, 101)[0] == 85 > 7*6*2
    # Unneeded second characteristic and a rank-five Fourier control.
    assert echelon(M, 103)[0] == 85
    assert echelon(flatten(C), 101)[0] <= 5*4*2
    print("56 reduced squares (6 cyclic, 50 exceptional); tangency rank 85 mod 101 and 103.")
