"""Directional Erdős #366 all-moduli local criterion and finite replay."""
from functools import lru_cache
from math import gcd, isqrt
from collections import Counter


@lru_cache(maxsize=None)
def support(n):
    out = []
    for p in range(2,isqrt(n)+1):
        if p*p > n:
            break
        if n%p == 0:
            n //= p
            if n%p == 0:
                return None
            out.append(p)
    if n>1:
        out.append(n)
    return tuple(out)


def obstruction(b,c,d):
    """Squarefree coprime b,c,d; returns prime certifying an obstruction."""
    A=b**4*c**5
    B=d**3
    assert gcd(A,B)==1
    if A%2==0 and B%8!=7:
        return 2
    if A%3==0 and B%3!=2:
        return 3
    if B%3==0 and A%9 not in (1,8):
        return 3
    for p in support(b)+support(c):
        if p>=5 and pow(-B,(p-1)//2,p)!=1:
            return p
    for p in support(d):
        if p>=5 and p%3==1 and pow(A,(p-1)//3,p)!=1:
            return p
    return None


@lru_cache(maxsize=None)
def powers(k,m):
    return tuple({pow(x,k,m) for x in range(m)})


def brute(A,B,m):
    targets={(1+B*x)%m for x in powers(2,m)}
    return any(A*y%m in targets for y in powers(3,m))


def classify_test_at(A,B,p):
    if p==2:
        return A%2==1 or B%8==7
    if p==3:
        if A%3==0: return B%3==2
        if B%3==0: return A%9 in (1,8)
        return True
    if A%p==0:
        return pow(-B,(p-1)//2,p)==1
    if B%p==0:
        return p%3!=1 or pow(A,(p-1)//3,p)==1
    return True


def controls():
    cases=0
    for b in range(1,19):
        for c in range(1,19):
            if support(b) is None or support(c) is None or gcd(b,c)!=1:
                continue
            for d in range(1,26):
                if support(d) is None or gcd(b*c,d)!=1: continue
                A=b**4*c**5;B=d**3
                for p,k in ((2,6),(3,4),(5,3),(7,3),(11,2),(13,2),(17,2),(19,2)):
                    assert brute(A,B,p**k)==classify_test_at(A,B,p)
                    cases+=1
    print(f"direct modular prime-power controls: {cases}")


def census(K, dcap):
    ks=[]
    bcap=isqrt(isqrt(K))
    for b in range(1,bcap+1):
        if support(b) is None: continue
        c=1
        while b**4*c**5<=K:
            if support(c) is not None and gcd(b,c)==1:
                ks.append((b,c))
            c+=1
    ds=[d for d in range(1,dcap+1) if support(d) is not None]
    cnt=Counter()
    tot=0
    for b,c in ks:
        for d in ds:
            if gcd(b*c,d)!=1: continue
            tot+=1
            cnt[obstruction(b,c,d)]+=1
    print(f"A limit {K}, d limit {dcap}: A_count={len(ks)}, d_count={len(ds)}, "
          f"coprime={tot}, locally_soluble={cnt[None]}, obstructed={tot-cnt[None]}")
    print("first rejecting prime counts", sorted((p,n) for p,n in cnt.items() if p))


if __name__ == '__main__':
    controls()
    census(10**9,2000)
