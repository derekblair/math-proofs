from itertools import combinations, permutations, product
from fractions import Fraction as Q
from math import prod
import random
import contextlib,io,runpy

# Import the ear census without depending on the quotient closure implementation.
with contextlib.redirect_stdout(io.StringIO()):
    census=runpy.run_path("ten-scout.py")
nE=list(census["levels"][10].values())
rng=random.Random(2385973)
def word(n,H,A,U,x):
    return prod(U[i][x[i]] for i in range(n))*prod(A[u,v][x[u]][x[v]] for u,v in H)
def fixtures(n,H,N):
    S={e for e in combinations(range(N),2) if rng.randrange(5)}
    A={e:[[rng.randrange(-2,3) if tuple(sorted((x,y))) in S else 0 for y in range(N)] for x in range(N)] for e in H}
    U=[[rng.randrange(-2,3) for x in range(N)] for i in range(n)]
    return S,A,U
def ear_path(n,H):
    adj=[{b if a==u else a for a,b in H if u in (a,b)} for u in range(n)]
    for a,b in H:
        def walk(s):
            v=s[-1]
            if v==b:return s if 3<=len(s)<=9 else None
            if len(adj[v])!=2:return None
            nxt=next(iter(adj[v]-{s[-2]}))
            return walk(s+[nxt]) if nxt not in s else None
        for x in sorted(adj[a]-{b}):
            ans=walk([a,x])
            if ans:return ans

checks=0
for n,H in nE:
    path=ear_path(n,H)
    if not path:continue
    N=3 if n>7 else 4
    S,A,U=fixtures(n,H,N)
    interior=path[1:-1];rem=[i for i in range(n) if i not in interior]
    a,b=path[0],path[-1];p=set(interior)
    # Independent forward sparse transfer through ear roles.
    def fact(u,v,i,j):return A[min(u,v),max(u,v)][i][j] if u<v else A[min(u,v),max(u,v)][j][i]
    Z={}
    for i,j in S|{(j,i) for i,j in S}:
        d={i:1}
        for u,v in zip(path,path[1:]):
            d={y:sum(val*fact(u,v,x,y) for x,val in d.items())*(U[v][y] if v in p else 1) for y in range(N)}
        Z[i,j]=d[j]
    r=0
    for out in product(range(N),repeat=len(rem)):
        t=dict(zip(rem,out))
        r+=Z.get((t[a],t[b]),0)*prod(U[u][t[u]] for u in rem)*prod(A[u,v][t[u]][t[v]] for u,v in H if u in t and v in t)
    assert r==sum(word(n,H,A,U,x) for x in product(range(N),repeat=n))
    checks+=1
assert checks==67
print("SIGNED EAR CHECKS",checks)

uw=[]
for n,H in nE:
    if n!=6:continue
    u=next((u for u in range(n) if sum(u in e for e in H)==5),None)
    if u is None:continue
    for it in range(8):
        N=5 if it%2==0 else 6
        S,A,U=fixtures(n,H,N)
        if it>=6: # fully supported unweighted control, ensure nonzero
            S=set(combinations(range(N),2))
            A={e:[[int(x!=y) for y in range(N)] for x in range(N)] for e in H}
            U=[[1]*N for _ in range(n)]
        r=0
        rem=[i for i in range(n) if i!=u]
        for v in range(N):
            Nv=[i for i in range(N) if tuple(sorted((i,v))) in S]
            for x in product(Nv,repeat=n-1):
                t=dict(zip(rem,x));t[u]=v
                r+=word(n,H,A,U,t)
        brute=sum(word(n,H,A,U,x) for x in product(range(N),repeat=n))
        assert r==brute
        uw.append(r)
assert len(uw)>0 and any(uw)
print("SIGNED APEX CHECKS",len(uw),"nonzero",sum(x!=0 for x in uw))

# Rational exponent gates independently bound with conservative terminal ceilings.
w=Q(2372,1000);wnew=Q(9,4);g=Q(3252,1000)
assert 1+Q(5,3)*(1-1/w)<Q(1965,1000)
d=Q(304,1000);h=1-d
assert max(Q(3,2)*(1+d),1+h*(w-1),1+h+d*(w-2))<=Q(1956,1000)
d=Q(44,100);h=1-d;r=Q(13,100);s=Q(316,1000)
assert max(1+2*d,1+d*wnew,(1+h*(wnew-1)),1+d*(g-1),1+2*r+h*(wnew-1),2*h+1-r,1+h*Q(168,100))<Q(1991,1000)
assert max(h*g,1+d*wnew,1+2*d,1+3*s,h*g+d-s)<Q(1991,1000)
print("TEN EDGE FRACTIONAL EXPONENT GATES PASS")
