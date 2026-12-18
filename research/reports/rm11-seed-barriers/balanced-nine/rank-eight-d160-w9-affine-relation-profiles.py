#!/usr/bin/env python3
"""Exact doubled-pair profiles of nine distinct points by affine relation rank.

Use even physical supports in F_2^9 for differences. Quotient the even
subspace by an admissible relation code R; each distinct pair's image is
its canonical minimum coset representative. No relation of weight two is
allowed because the nine sites are distinct.
"""
from collections import Counter, defaultdict
from itertools import combinations

pairs = tuple((1 << i) ^ (1 << j) for i, j in combinations(range(9), 2))
vectors = tuple(a for a in range(1, 512) if a.bit_count() in (4, 6, 8))

def rank(xs):
    basis = {}
    for a in xs:
        while a:
            b = a.bit_length()
            if b not in basis:
                basis[b] = a
                break
            a ^= basis[b]
    return len(basis)

def code_banks(maximum=3):
    bank = {(0,)}
    for d in range(maximum + 1):
        yield bank
        if d == maximum:
            return
        larger = set()
        for R in bank:
            for a in vectors:
                if a in R or any((r ^ a).bit_count() == 2 for r in R):
                    continue
                larger.add(tuple(sorted((*R, *(a ^ r for r in R)))))
        bank = larger

def profile(R):
    def reduce(a):
        return min(a ^ r for r in R)
    m = Counter(map(reduce, pairs))
    assert 0 not in m and sum(m.values()) == 36
    w4 = sum(r.bit_count() == 4 for r in R)
    # Each 4-circuit gives exactly three pair collisions.
    assert sum(c*(c-1)//2 for c in m.values()) == 3*w4
    doubles = {a for a,c in m.items() if c >= 2}
    assert all(reduce(a) == a for a in doubles)
    # Coset minima need not be linear. Including R before taking
    # rank computes the span dimension intrinsically in the quotient.
    return (w4, len(doubles), rank((*R, *doubles)) - rank(R),
            tuple(sorted(Counter(c for c in m.values() if c >= 2).items())))

if __name__ == '__main__':
    for d, bank in enumerate(code_banks()):
        counts = Counter(map(profile, bank))
        print(f'affine_rank={8-d} codes={len(bank)} max_double={max(k[1] for k in counts)}')
        for p,n in sorted(counts.items()):
            print(f'  {p}: {n}')
