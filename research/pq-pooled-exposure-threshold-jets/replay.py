#!/usr/bin/env python3
"""Exact prime-field rank/reconstruction controls; no cryptographic operations."""
from itertools import product, combinations
from collections import Counter
from math import comb
from fractions import Fraction

P=65537

def matrix_rank(a):
    if not a:return 0
    a=[list(r) for r in a]
    n=len(a);m=len(a[0]);r=0
    for j in range(m):
        i=next((i for i in range(r,n) if a[i][j]%P),None)
        if i is None:continue
        a[i],a[r]=a[r],a[i]
        z=pow(a[r][j]%P,-1,P)
        a[r]=[(x*z)%P for x in a[r]]
        for i in range(r+1,n):
            c=a[i][j]
            if c:a[i]=[(x-c*y)%P for x,y in zip(a[i],a[r])]
        r+=1
        if r==n:break
    return r

def row(beta,alpha,k,b,eps):
    return [sum(
        comb(d,j)*pow(beta,d-j,P)*pow(alpha,j+1,P)*pow(eps,j,P)
        for j in range(min(k,d+1)))%P for d in range(b)]

K=(3,3,2,4); N=(5,5,4,6); B=6; EPS=73
R=[[row(j+1,a,k,B,EPS) for a in range(1,n+1)]
    for j,(k,n) in enumerate(zip(K,N))]
placements=Counter()
for e in product(*(range(k+1) for k in K)):
    if sum(e)>B:continue
    for picks in product(*(combinations(range(n),u) for n,u in zip(N,e))):
        A=[R[j][i] for j,inds in enumerate(picks) for i in inds]
        assert matrix_rank(A)==sum(e),(e,picks)
        placements[sum(e)]+=1

recon=0
for j,(n,k) in enumerate(zip(N,K)):
    for I in combinations(range(1,n+1),k+1):
        V=[(a,R[j][a-1]) for a in I]
        lam=[]
        for a,_ in V:
            l=1
            for z in I:
                if z!=a:l=l*(-z)*pow((a-z)%P,-1,P)%P
            lam.append(l)
        assert sum(lam)%P==1
        assert all(sum(l*v[d] for l,(_,v) in zip(lam,V))%P==0 for d in range(B))
        recon+=1

# Count maximal roster polynomials and their upper degree exactly at a
# common 128-bit ambient field size (no successful sample claimed here).
def roster_count_degree(N,K,b):
    count=Counter({0:1})
    deg={0:0}
    for n,k in zip(N,K):
        c=Counter(); d={}
        for s,v in count.items():
            for e in range(min(k,b-s)+1):
                c[s+e]+=v*comb(n,e)
                d[s+e]=max(d.get(s+e,-1),deg[s]+e*(k-e))
        count,deg=c,d
    return count[b],deg[b]
M,D=roster_count_degree((15,)*16,(6,)*16,24)
assert M*D<2**128-1
pr=Fraction(M*D,2**128-1)
print(f"rank checks {sum(placements.values())}, by size {sorted(placements.items())}")
print(f"local reconstruction checks {recon}")
print(f"16 contexts, 15 trustees/context, threshold 7, budget 24: determinant degree <= {D}; bad epsilon probability <= {float(pr):.12g}")
print("128-bit common field: fresh masks 96 words (1536 B); pool 24 words (384 B); one ML-KEM envelope per cell unchanged")
print("DETERMINISTIC-EXACT-REPLAY-PASS")

# An explicit common GF(2^128), with its embedded GF(16). The reduction
# polynomial is independently checked by the Rabin irreducibility criterion.
MOD=(1<<128)|0x87
def mul2(a,b):
    z=0
    while b:
        if b&1:z^=a
        b>>=1; a<<=1
        if a>>128:a^=MOD
    return z
def exp2(a,n):
    z=1
    while n:
        if n&1:z=mul2(z,a)
        n>>=1;a=mul2(a,a)
    return z
def gcd2(a,b):
    while b:
        while a.bit_length()>=b.bit_length():
            a^=b<<(a.bit_length()-b.bit_length())
        a,b=b,a
    return a
x=2
assert gcd2(MOD,exp2(x,1<<64)^x)==1
assert exp2(x,1<<128)==x
for v in range(2,257):
    g=exp2(v,((1<<128)-1)//15)
    if g!=1 and exp2(g,3)!=1 and exp2(g,5)!=1:
        assert exp2(g,15)==1
        break
else:raise AssertionError("GF(16) generator not found")
sub=[exp2(g,j) for j in range(15)]
assert len(set(sub))==15
assert all(exp2(z,16)==z for z in sub) and exp2(x,16**16)!=x
# The only maximal proper intermediate subfield over GF(16) has degree 16.
Z,D=roster_count_degree((15,)*8,(4,)*8,8)
assert D==24<32
print(f"Explicit common GF(2^128): 8×15, threshold 5, budget 8, {Z} exact size-eight rosters, D={D}<32.")
print("Fresh masks: 32 field words (512 B); pooled: 8 (128 B). Identical share lengths and 130560 B raw ML-KEM-768 ciphertexts.")
print("IRREDUCIBILITY-AND-DETERMINISTIC-FIELD-CAP-PASS")

# Toy exact adaptive-view equality: classical requester chooses its next
# cell from prior plaintext. The authoritative abstract filter is ideal.
TAGS=[(j,a) for j in range(2) for a in range(1,4)]
def tiny_view(s,r):
    seen={};tr=[]
    def query(cell):
        if cell not in TAGS or cell in seen or len(seen)==2:
            tr.append((cell,None))
            return None
        j,a=cell
        y=(s[j]+a*(r[0]+j*r[1])+3*a*a*r[1])%11
        seen[cell]=y
        tr.append((cell,y))
        return y
    y=query((0,1))
    opts=[(0,2),(0,3),(1,1),(1,2),(1,3)]
    z=query(opts[y%5]);assert z is not None
    assert query(TAGS[(y+z)%6]) is None
    return tuple(tr)
reference=None
for s in product(range(11),repeat=2):
    table=Counter(tiny_view(s,r) for r in product(range(11),repeat=2))
    assert len(table)==121 and set(table.values())=={1}
    if reference is None: reference=table
    assert table==reference
print("121×121 exhaustive toy adaptive transcript distributions matched; over-budget/repeat requests denied.")

def mixed_view(s,r):
    seen=[{},{}];tr=[]
    def query(j,a):
        if a in seen[j] or sum(min(2,len(d)) for d in seen)+(len(seen[j])<2)>3:
            tr.append((j,a,None));return None
        f=(r[0]+j*r[1]+j*j*r[2])%11
        d=(r[1]+2*j*r[2])%11
        y=(s[j]+a*f+a*a*d)%11
        seen[j][a]=y;tr.append((j,a,y));return y
    y=query(0,1)
    a=2+(y%2)
    z=query(0,a)
    v=query(0,5-a)
    vals=[y,z,v];coords=[1,a,5-a]
    got=0
    for i,x in enumerate(coords):
        fac=1
        for u in coords:
            if u!=x:fac=fac*(-u)*pow((x-u)%11,-1,11)%11
        got=(got+fac*vals[i])%11
    assert got==s[0]
    a=1+((y+v+got)%3)
    b=query(1,a);assert b is not None
    assert query(1,1+(a%3)) is None
    return tuple(tr)
for public_secret in range(11):
    tables=[Counter(mixed_view((public_secret,secret),r)
              for r in product(range(11),repeat=3)) for secret in range(11)]
    assert len(tables[0])==1331 and set(tables[0].values())=={1}
    assert all(t==tables[0] for t in tables)
print("11×11×1331 exact mixed qualified/subthreshold views: hidden context remains indistinguishable.")
