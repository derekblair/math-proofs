"""Enumerate the weighted graphs in the five-blank proof at p = 22."""
from collections import Counter
from itertools import combinations
from math import comb


def enumerate_graphs():
    # First three vertices have weight two, others weight one.
    # Insert only edges preserving triangle freedom. Test common
    # neighbor upper bounds at the leaves, including every pair.
    w = (2,2,2,1,1,1,1)
    pairs = list(combinations(range(7), 2))
    adj = [0]*7
    thin = Counter()
    feasible = Counter()
    maximum = Counter()

    def visit(r, internal, H):
        if r == len(pairs):
            thin[internal] += 1
            if all((adj[u] & adj[v]).bit_count() <= 6-w[u]-w[v] for u, v in pairs):
                feasible[internal] += 1
                maximum[internal] = max(maximum[internal], H)
            return
        u, v = pairs[r]
        visit(r+1, internal, H)
        if not adj[u] & adj[v]:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            visit(r+1, internal+(v < 3), H+w[u]*w[v])
            adj[u] ^= 1 << v
            adj[v] ^= 1 << u

    visit(0, 0, 0)
    assert set(thin) == {0,1,2}
    print('edges on triples, triangle-free graphs, pass common bounds, max H')
    for k in range(3):
        print(k, thin[k], feasible[k], maximum[k])
        assert maximum[k] <= 21


def costs():
    # Full groups cost at least six contacts and each other row at
    # least five. The six rows cost at least 22 + 12 = 34.
    for g in range(5):
        assert g+2 <= max(5, 6 if g==4 else 0)
    for i in range(5):
        d = 9-i-(i==0)
        assert (9-i)*comb(6-i, 2)+d*(i*(9-i)//2) >= 129-19*i+6*(i==0)+2*(i==1)
    assert 34*129-15*(160-4*9) == 2526
    need = 2*(2526+6*5+2*22-14*131-19*39)-(40-34)
    # For a four-mark label, at most three neighbors of weight one,
    # and remaining total weight seven.
    assert 2*(3*3+7*7//4) == 42 < need == 44
    print('ordered weight required, upper limit', need, 42)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    costs()
    enumerate_graphs()
