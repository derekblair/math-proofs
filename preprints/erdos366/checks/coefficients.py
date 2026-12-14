"""Independent finite controls for PR 167. Python 3, standard library only."""
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import gcd, isqrt


@cache
def composite(n):
    return any(n % i == 0 for i in range(2, isqrt(n) + 1))


def prime_list(n):
    return [p for p in range(2, n + 1) if not composite(p)]


PRIMES = prime_list(10000)


def factors(n):
    return [p for p in PRIMES if p <= n and n % p == 0]


def squarefrees(n):
    return [i for i in range(1, n + 1) if all(i % (p*p) for p in PRIMES if p*p <= n)]


def coefficients(limit):
    roots = squarefrees(isqrt(isqrt(limit)))
    for b in roots:
        for c in roots:
            a = b**4*c**5
            if a > limit:
                break
            if gcd(b,c) == 1:
                yield a, factors(b*c)


@cache
def residues(p, k):
    return {pow(v,k,p) for v in range(p)}


def local():
    # Test the small prime powers literally, along with the other coefficient primes.
    rows = list(coefficients(10**9))
    cols = [(d,d**3,factors(d)) for d in squarefrees(2000)]
    def exists(a,b,m):
        return any((a*v-b*u-1)%m == 0 for v in residues(m,3) for u in residues(m,2))
    total = soluble = 0
    for a,ps in rows:
        for d,b,qs in cols:
            if gcd(a,d) == 1:
                total += 1
                soluble += (exists(a,b,8) and exists(a,b,9)
                            and all(-b%p in residues(p,2) for p in ps if p>3)
                            and all(a%p in residues(p,3) for p in qs if p>3))
    print('local',len(rows),len(cols),total,total-soluble,soluble)
    assert (len(rows),len(cols),total,soluble)==(249,1215,211189,30137)


def pell():
    ds = squarefrees(10000)
    by_e = defaultdict(list)
    for d in ds:
        div = [1,2]
        for p in factors(d):
            if p%3 == 1:
                div += [t*p for t in div]
        for e in div[1:]:
            by_e[e].append(d)
    ranks, square, steps, max_k = 0, [], 0, 0
    for e, possible in by_e.items():
        # The linear map has determinant one, so there is no transient tail.
        c,w = 1,0
        for k in range(1,e*e+1):
            c,w = (2*c+3*w)%e,(c+2*w)%e
            steps += 1
            if c==0 or (c,w)==(1,0):
                break
        else:
            raise ArithmeticError(e)
        if c:
            continue
        ranks += 1
        max_k = max(max_k,k)
        C,W = 1,0
        for j in range(k):
            last = W
            C,W = 2*C+3*W,C+2*W
        assert C%e==0
        if isqrt(C//e)**2 != C//e:
            continue
        square.append((e,k))
        x = 1 + 3*C*last
        if x >= 2:
            for d in possible:
                t,r = divmod(x**3-1,d**3)
                assert r or isqrt(t)**2 != t, (x,d)
    print('Pell',len(ds),len(by_e),'steps',steps,'ranks',ranks,'max k',max_k,'squares',square)
    control = set(squarefrees(999)) - {1}
    print("control inputs", len(control), "extra", len(control - by_e.keys()), "combined",len(control | by_e.keys()))
    assert (len(ds),len(by_e),len(control - by_e.keys()))==(6083,1875,447)


def root3(n):
    u = 1 << ((n.bit_length()+2)//3)
    while u**3 > n:
        u = (2*u + n//(u*u))//3
    assert u**3 <= n < (u+1)**3
    return u


def both():
    # Use Legendre directly on a single rational approximation. Rounding costs
    # less than 1/(6*x^2) for x <= 10^50, while a solution with x >= 2 has
    # y >= x and irrational approximation error < 1/(3*x^3).
    height, scale = 10**150,10**102
    ks = sorted(a for a,ps in coefficients(10**13))
    assert len(set(ks)) == len(ks)
    @cache
    def differences(m,a,b):
        return any((a*v-b*u)%m in (1,m-1) for v in residues(m,3) for u in residues(m,3))
    total = passed = 0
    for b,a in combinations(ks,2):
        if gcd(a,b)>1:
            continue
        total += 1
        if not all(differences(m,a%m,b%m) for m in (9,7,13,19,31,37,81,64,27,43)):
            continue
        passed += 1
        z = root3(a//b)
        assert all(abs(a-b*y**3)!=1 for y in (z,z+1))
        r,s = root3(a*scale**3//b),scale
        x0,x,y0,y = 1,0,0,1
        while s:
            q,t = divmod(r,s)
            x0,x = x,x0+q*x
            y0,y = y,y0+q*y
            ax = a*x**3
            if ax>height:
                break
            by = b*y**3
            assert by>height or abs(ax-by)!=1, (a,b,x,y)
            r,s = s,t
    print('both 3-full',len(ks),total,passed)
    assert (len(ks),total,passed)==(2692,2122124,527326)


if __name__=='__main__':
    local()
    pell()
    both()
