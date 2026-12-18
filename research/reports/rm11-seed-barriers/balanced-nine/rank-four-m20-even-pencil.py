"""Exact bin and rank checks for the distance-146 twenty-defect pencil."""
from collections import Counter
from itertools import combinations
import numpy as np

H = np.array([[1-2*((a&b).bit_count()%2) for b in range(16)]
              for a in range(16)], dtype=np.int64)
PAIRS = tuple(x for x in range(16) if x.bit_count() == 2)
HIGH = tuple(x for x in range(16) if x.bit_count() > 2)
NONZERO = (np.arange(16) != 0).astype(np.int64)


def pf(m):
    return (((m>>0)&1)*((m>>5)&1)) ^ (((m>>1)&1)*((m>>4)&1)) ^ (((m>>2)&1)*((m>>3)&1))


def q(a):
    return ((a&3)==3) ^ ((a&12)==12) ^ ((a>>2)&1) ^ ((a>>3)&1)


def supports(k):
    if k == 0:
        yield ()
        return
    if k == 1:
        yield (0,)
        return
    for dim in range(1, min(4, k-1)+1):
        basis = (0,)+tuple(1<<i for i in range(dim))
        rest = tuple(a for a in range(1<<dim) if a not in basis)
        for others in combinations(rest,k-len(basis)):
            yield basis+others


def inverse(s, root):
    assert np.all(s.sum(axis=1) == 16*root)
    j = s @ H
    keep = np.all((j%32 == 0) & (abs(j) <= 256), axis=1)
    return j[keep]//16


def polar(f):
    a = f.copy()
    for i in range(4):
        for z in range(16):
            if z>>i&1:
                a[:,z] ^= a[:,z^(1<<i)]
    assert not np.any(a[:,HIGH])
    return a[:,PAIRS] @ (1<<np.arange(6))


def check_spaces():
    terms = tuple(a for a in range(16) if a.bit_count() <= 2)
    C = (np.arange(1<<len(terms))[:,None] >> np.arange(len(terms)))&1
    T = np.array([[int(a&t==t) for t in terms] for a in range(16)])
    F = C @ T.T % 2
    A = [a for a in range(16) if q(a)]
    assert len(A)==10
    zeros_on_A = {tuple(r) for r in F if not any(r[A])}
    assert zeros_on_A == {(0,)*16, tuple(1-q(a) for a in range(16))}
    rank4 = pf(polar(F))==1
    assert set(F[rank4].sum(axis=1)) == {6,10}
    bent = (abs((1-2*F)@H)==4).all(axis=1)
    assert (bent == rank4).all()
    for d in range(64):
        l = pf(d)
        t = [pf(x)^pf(x^d)^l for x in range(64)]
        assert all(t[x]^t[y]==t[x^y] for x in range(64) for y in range(64))


def check_u():
    signs = np.ones((1<<15,16),dtype=np.int64)
    signs[:,1:] = 1-2*((np.arange(1<<15)[:,None]>>np.arange(15))&1)
    census = []
    for k in (0,2,4,6):
        n = m = 0
        for S in supports(k):
            scale = np.full(16,12,dtype=np.int64)
            if S:
                scale[list(S)] = 4
            s = signs*scale
            j = inverse(s[s.sum(axis=1)==0],0)
            b = (j//2)&1
            assert not np.any(pf(polar(b)))
            assert not np.any((abs((1-2*b)@H)==4).all(axis=1))
            n += 1
            m += len(j)
        census.append((k,n,m))
    return census


def check_v():
    census = []
    for k in range(1,6):
        for n2 in range(k+1):
            if (20-k-n2)%3:
                continue
            n10 = (20-k-n2)//3
            total = even = bent = 0
            for S in supports(k):
                spare = sorted(set(range(16))-set(S))
                placements = list(combinations(spare,n10))
                base = np.full((len(placements),16),-14,dtype=np.int64)
                base[:,list(S)] = -6
                base[np.arange(len(base))[:,None],np.array(placements)] = 10
                for T in combinations(S,n2):
                    s = base.copy()
                    if T:
                        s[:,list(T)] = 2
                    j = inverse(s,-4)
                    b = ((j//2)&1) ^ NONZERO
                    f = pf(polar(b))==1
                    assert (f==(abs((1-2*b)@H)==4).all(axis=1)).all()
                    total += len(s)
                    even += len(j)
                    bent += int(f.sum())
            assert 0 < even <= total
            assert (bent==0 if k%2==0 else bent==even)
            census.append((k,n2,n10,total,even,bent))
    return census


def check_pencil_dimension():
    # Enumerate each binary subspace exactly once, adding all possible
    # one-dimensional extensions at each step.
    subspaces = {frozenset((0,))}
    totals = []
    valid = []
    while subspaces:
        totals.append(len(subspaces))
        n = 0
        for W in subspaces:
            cosets = {frozenset(x^w for w in W) for x in range(64)}
            tests = [frozenset(map(pf,C)) for C in cosets]
            n += int(frozenset((0,)) in tests and frozenset((1,)) in tests)
        valid.append(n)
        subspaces = {W | frozenset(x^w for w in W)
                     for W in subspaces for x in range(64) if x not in W}
    assert totals == [1,63,651,1395,651,63,1]
    assert valid == [1,63,315,0,0,0,0]
    print("Common pencil directions by dimension:",valid)


def main():
    check_spaces()
    check_pencil_dimension()
    u = check_u()
    v = check_v()
    print("U: k, support templates, valid signed rows:",u)
    print("V: k, n2, n10, tested, valid even, bent:",v)
    assert u == [(0,1,435),(2,1,232),(4,2,390),(6,17,3247)],u
    assert v == [(1,1,6,5005,280,280),(2,0,6,3003,203,0),
                 (3,2,5,3861,216,216),(4,1,5,6336,408,0),
                 (4,4,4,990,77,0),(5,0,5,2310,123,123),
                 (5,3,4,16500,894,894)],v

if __name__ == '__main__':
    main()
