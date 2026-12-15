"""Exact bounded diagonal-cubic census (Python 3.10+, standard library)."""
from math import gcd, isqrt
from itertools import combinations
import argparse


def iroot(n, p):
    if n < 2:
        return n
    r = 1 << ((n.bit_length() + p - 1) // p)
    while True:
        s = ((p - 1)*r + n // r**(p-1)) // p
        if s >= r:
            assert r**p <= n < (r+1)**p
            return r
        r = s


def kernels(bound):
    cap = iroot(bound, 4)
    good = bytearray(b"\1") * (cap+1)
    for p in range(2, isqrt(cap)+1):
        sq = p*p
        good[sq::sq] = b"\0" * (cap//sq)
    out = []
    for c in range(1, iroot(bound, 5)+1):
        if not good[c]:
            continue
        c5 = c**5
        for b in range(1, iroot(bound//c5, 4)+1):
            if good[b] and gcd(b,c) == 1:
                out.append(b**4 * c5)
    assert len(out) == len(set(out))
    return sorted(out)


def modular(mod):
    values = [set(a*(x*x*x%mod)%mod for x in range(mod))
              for a in range(mod)]
    return [[bool(U.intersection({(u+1)%mod for u in V})
                  or V.intersection({(u+1)%mod for u in U}))
             for V in values] for U in values]


def convergents(A, B, xmax):
    # Recover common CF partial quotients of two exact enclosing rational
    # numbers. Refine and restart if a rational pole is reached too early.
    # For distinct coprime canonical kernels the enclosed root is irrational.
    bits = xmax.bit_length()*3 + 24
    while True:
        S = 1 << bits
        u = iroot((A*S**3)//B, 3)
        n0, n1, d0, d1 = u, u+1, S, S
        a0, a1, b0, b1 = 0, 1, 1, 0
        seen = []
        while d0 and d1:
            c = n0//d0
            if c != n1//d1:
                break
            a, b = c*a1+a0, c*b1+b0
            if b > xmax:
                return seen
            seen.append((a,b))
            a0,a1,b0,b1 = a1,a,b1,b
            n0,d0,n1,d1 = d0,n0-c*d0,d1,n1-c*d1
        bits *= 2


def solve(A, B, xmax, height):
    assert A > B and B > 0
    # x=1 checked independently, regardless of the first convergent
    y = iroot(A//B, 3)
    hits = []
    if xmax >= 1:
        for v in (y,y+1):
            if max(A,B*v**3) <= height and abs(A-B*v**3) == 1:
                hits.append((1,v))
    for y,x in convergents(A,B,xmax):
        if x > 1 and max(A*x**3,B*y**3) <= height and abs(A*x**3-B*y**3)==1:
            hits.append((x,y))
    return hits


def controls():
    for A in range(2,90):
        for B in range(1,A):
            if gcd(A,B) != 1 or iroot(A,3)**3 == A and iroot(B,3)**3 == B:
                continue
            expected=[]
            for x in range(1,33):
                y=iroot(A*x**3//B,3)
                expected += [(x,z) for z in (y,y+1) if abs(A*x**3-B*z**3)==1]
            assert sorted(solve(A,B,32,10**100)) == expected
    assert 16 in kernels(10**7) and 32 in kernels(10**7)
    assert 64 not in kernels(10**7)


def main(K, H):
    controls()
    ks = kernels(K)
    print("canonical kernels:",len(ks),flush=True)
    mods = [(m,modular(m)) for m in (9,7,13,19,31,37,81,64,27,43)]
    coprime = local = 0
    hits = []
    for B,A in combinations(ks,2):
        if gcd(A,B)>1:
            continue
        coprime+=1
        if any(not tab[A%m][B%m] for m,tab in mods):
            continue
        local+=1
        for x,y in solve(A,B,iroot(H//A,3),H):
            hits.append((A,B,x,y,A*x**3,B*y**3))
    print(f"K={K}, H={H}, coprime={coprime}, local_survivors={local}, hits={len(hits)}")
    for h in hits:
        print(*h)


if __name__ == "__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("K",type=int)
    ap.add_argument("H",type=int)
    a=ap.parse_args()
    main(a.K,a.H)
