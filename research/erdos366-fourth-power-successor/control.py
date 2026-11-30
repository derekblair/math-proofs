"""Exhaustive, independently sieved control for the endpoint and final predicates."""
import collections
import subprocess
import sys
from math import isqrt

binary = sys.argv[1]
n = int(sys.argv[2]) if len(sys.argv) > 2 else 100000
assert 2 <= n <= 100000
spf = list(range(n+2))
for p in range(2,isqrt(n+1)+1):
    if spf[p] == p:
        for m in range(p*p,n+2,p):
            if spf[m] == m:
                spf[m] = p
primes = [p for p in range(2,n+2) if spf[p] == p]
def factor(n):
    for p in primes:
        if p*p > n: break
        if n % p == 0:
            v = 0
            while n % p == 0: n //= p; v += 1
            yield p,v
    if n > 1: yield n,1

def full_odd(n):
    while n % 2 == 0: n //= 2
    while n > 1:
        p = spf[n]
        n //= p
        if n % p: return False
        while n % p == 0: n //= p
    return True

candidates = [x for x in range(2,n+1) if full_odd(x-1) and full_odd(x+1)]
# Literal independent valuations of the three large factors, without using
# the C++ residual prime restriction or reduction to square or cube.
hits = []
for x in candidates:
    c = collections.Counter()
    for f in (x-1,x+1,x*x+1): c.update(dict(factor(f)))
    if all(e != 1 for e in c.values()): hits.append(x)

lines = subprocess.check_output([binary,str(n)],text=True).splitlines()
out_c = [int(s[7:]) for s in lines if s.startswith("linear=")]
out_h = [int(s[4:]) for s in lines if s.startswith("hit=")]
assert sorted(out_c) == candidates and sorted(out_h) == hits
print("literal control",n,"candidates",len(candidates),"hits",len(hits))
