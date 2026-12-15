from itertools import combinations
from math import gcd,isqrt,prod
from re import fullmatch
from pathlib import Path

choices={3:[3],4:[2,4],5:[5],6:[2,3,6],8:[2,4,8],10:[2,5,10],12:[2,3,4,6,12]}
def vals(x):
    return {1:x-1,2:x+1,3:(x+1)*x+1,4:x*x+1,5:(((x+1)*x+1)*x+1)*x+1,
            6:(x-1)*x+1,8:x**4+1,10:(((x-1)*x+1)*x-1)*x+1,12:(x*x-1)*x*x+1}
N=1002000
s=bytearray(N+1)
pr=[]
for p in range(2,N+1):
    if not s[p]:
        pr.append(p)
        if p*p<=N:s[p*p::p]=bytes([1])*((N-p*p)//p+1)
def fact(a):
    v={}
    for p in pr:
        if p*p>a:break
        e=0
        while a%p==0:a//=p;e+=1
        if e:v[p]=e
    if a>1:v[a]=1
    return v
def bare(n,k):
    # Exact independent factorization after removing exceptional primes.
    for p in (2,3,5):
        if k%p==0:
            while n%p==0:n//=p
    return all(e>=2 for e in fact(n).values())
counts={k:[0,0,[]] for k in choices}
for a in range(2,1001):
    allv=vals(a)
    for k,ds in choices.items():
        decomp=[allv[d] for d in [1]+ds]
        assert prod(decomp)+1==a**k
        for x,y in combinations(decomp,2):
            g=gcd(x,y)
            for p in (2,3,5):
                if k%p==0:
                    while g%p==0:g//=p
            assert g==1
        C=counts[k]
        if not bare(a-1,k):continue
        C[0]+=1;C[1]+=a
        pf={}
        for b in decomp:
            for p,e in fact(b).items():pf[p]=e+pf.get(p,0)
        if all(e>=2 for e in pf.values()):C[2].append(a)
for k,(cnt,total,hits) in counts.items():
    lines=Path(f'control-{k}.log').read_text().strip().splitlines()
    refs=[int(l.split()[2]) for l in lines if l.startswith('SUCCESS ')]
    assert refs==hits
    row=[l for l in lines if l.startswith('POWER ')]
    assert len(row)==1
    m=fullmatch(fr'POWER {k} bases 2 1000 candidates (\d+) sum (\d+) exception_ok (\d+) answers (\d+)',row[0])
    assert m and int(m[1])==cnt and int(m[2])==total and int(m[4])==len(hits)
print("Separate Python exact integer factor checks: 999 bases per exponent, seven exponents; first candidates and final answers match.")
