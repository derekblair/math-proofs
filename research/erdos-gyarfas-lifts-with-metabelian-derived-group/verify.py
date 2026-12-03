import json
from pathlib import Path
from itertools import combinations
from math import gcd
from collections import defaultdict,Counter
def evaluate(kind,paths,q=0,packed=False,even_gaps=False,all_gaps=False):
    M=4 if kind=='k4' else 10;rank=3 if kind=='k4' else 4
    E={}
    def add(u,v,k=-1):
        z=tuple(int(k==i)for i in range(rank));E[u,v]=z;E[v,u]=tuple(-a for a in z)
    if kind=='k4':
        for i in range(1,4):add(0,i)
        for k,(a,b) in enumerate(combinations(range(1,4),2)):add(a,b,k)
    else:
        for i in range(5):add(i,5+i)
        for i in range(4):add(i,i+1);add(5+i,6+i,i)
    if packed:
        actual=paths
        paths=[[z%M for z in W]for W in actual]
    ell=len(paths[0])-1
    assert ell>0 and not ell&(ell-1) and len(paths)==6
    B={0:(paths[0][0],(0,)*rank)};used={B[0]}
    for idx,((a,b),P) in enumerate(zip(combinations(range(4),2),paths)):
        assert P[0]==B[a][0] and len(P)==ell+1
        v=B[a][1];W=[]
        for step,(x,z) in enumerate(zip(P,P[1:]),1):
            v=tuple(j+k for j,k in zip(v,E[x,z]))
            if q:v=tuple(a%q for a in v)
            if packed:
                k=sum(w<<i for i,w in enumerate(v))
                assert actual[idx][step]==M*k+z
            W.append((z,v))
        if b in B:assert B[b]==W[-1]
        else:
            assert W[-1]not in used;B[b]=W[-1];used.add(W[-1])
        inside=set(W[:-1])
        assert len(inside)==ell-1 and not inside&used
        used.update(inside)
    assert len(used)==6*ell-2
    if q:return len(used)
    by=defaultdict(list)
    for g,v in used:by[g].append(v)
    if even_gaps:
        D=set()
        for values in by.values():
            for x,y in combinations(values,2):
                ds=tuple(a-b for a,b in zip(x,y))
                if all(z%2==0 for z in ds):
                    v=tuple(z//2 for z in ds)
                    D.add(min(v,tuple(-z for z in v)))
        return D
    if all_gaps:
        return {tuple(a-b for a,b in zip(x,y)) for vs in by.values() for x,y in combinations(vs,2)}
    return Counter(gcd(*(a-b for a,b in zip(x,y)))for vs in by.values() for x,y in combinations(vs,2))

C=json.loads(Path(__file__).with_name('charts.json').read_text())
for name,data in C.items():
    L=data['paths']
    info=evaluate(name,L)
    assert len(L[0])-1 == data['ell']
    assert set(info) == {1,2}
    print(name,'integer chart:',data['ell'],'divisor counts',sorted(info.items()))
assert evaluate('k4',C['k4']['twoPacked'],2,True)==22
assert evaluate('ladder',C['ladder']['twoPaths'],2)==46
print('elementary-two finite charts: 22 and 46 distinct marked sites')

K0,K1=C["k4"]["parityRepresentative"]
assert evaluate("k4",K0,even_gaps=True)=={(-1,0,0),(-1,1,-1)}
assert evaluate("k4",K1,even_gaps=True)=={(-1,0,0),(0,-1,0)}
L0,L1=C["ladder"]["parityRepresentative"]
def reverse(P):
    return [[(4-x if x<5 else 14-x)for x in W]for W in P]
for j,P in zip((0,2,3,1),(L0,L1,reverse(L0),reverse(L1))):
    assert evaluate("ladder",P,even_gaps=True)=={tuple(-int(i==j)for i in range(4))}
print("full rank modulo two: two tetrahedral gap patterns and four ladder directions")

# The stored routes live in Z^4, not merely each of its line quotients.
from itertools import product
def direction(v):
    k=gcd(*v)
    assert k
    if next(a for a in v if a)<0:k=-k
    return tuple(a//k for a in v)

def prime_divisors(n):
    L=set();p=2
    while p*p<=n:
        if n%p==0:
            L.add(p)
            while n%p==0:n//=p
        p+=1
    if n>1:L.add(n)
    return L

def modline(u,p):
    v=tuple(x%p for x in u)
    z=next((a for a in v if a),0)
    return tuple(a*pow(z,-1,p)%p for a in v) if z else v

D=[evaluate("ladder",paths,all_gaps=True) for paths in C["ladder"]["rankThreeOdd"]]
assert len(D)==4
A=[set(map(direction,S)) for S in D]
assert not set.intersection(*A)
P=set()
for S in D:
    for v in S:P|=prime_divisors(gcd(*v))
for a,b in product(A[0],set.union(*A)):
    P|=prime_divisors(gcd(*(a[i]*b[j]-a[j]*b[i] for i,j in combinations(range(4),2))))
assert P=={2,3,5,7}
for p in P-{2}:
    possible=None
    for S in D:
        F={modline(a,p)for a in S}
        if (0,0,0,0) in F:continue
        possible=F if possible is None else possible&F
    assert possible==set()
print("ladder rank-three modulo every odd prime: four integer charts; exact checks at 3, 5, 7")
