from itertools import combinations
from fractions import Fraction
from random import Random
from collections import defaultdict

def prod(P,Q):
    rows=defaultdict(list)
    for (k,j),v in Q.items():
        rows[k].append((j,v))
    R=defaultdict(int)
    for (i,k),v in P.items():
        for j,w in rows[k]:
            R[i,j]+=v*w
    return {e:v for e,v in R.items() if v}

def tr(P): return {(j,i):v for (i,j),v in P.items()}
def sym(E): return dict(E)|tr(E)
def dot(P,Q): return sum(v*Q.get(e,0) for e,v in P.items())
def lit(P,n):
    return sum(P.get((a,b),0)*P.get((a,c),0)*P.get((b,c),0)
               for a,b,c in combinations(range(n),3))
def check(A,B,n):
    D={e:B.get(e,0)-A.get(e,0) for e in A.keys()|B.keys()}
    D={e:w for e,w in D.items() if w}
    P=prod(A,D)
    d3=lit(D,n)
    assert lit(B,n)-lit(A,n)==Fraction(dot(A,P)+dot(D,P),2)+d3
    assert len(P)<=len(prod({e:abs(x) for e,x in A.items()},{e:abs(x) for e,x in D.items()}))
def counter(m,t):
    assert 1<=t<=m
    A={}; B={}; W={}
    # Block 1. Both outer shores have t points and center k=0.
    for i in range(t):
        A[i,0]=B[0,i]=W[i,i]=1
    # Block 2. U center t, K t-to-m via one repeated degree-one attachment.
    for k in range(1,m+1):
        A[t,k]=B[k,t+k%t]=1
    for v in range(t,2*t): W[t,v]=1
    # Block 3. V center 2t; mirror.
    for k in range(m+1,2*m+1):
        A[2*t+k%t,k]=B[k,2*t]=1
    for u in range(2*t,3*t): W[u,2*t]=1
    AB=prod(A,B); AW=prod(tr(A),W); WB=prod(W,tr(B))
    assert len(AB)>=t*t and len(AW)>=m*t and len(WB)>=m*t
    assert A.keys()<=WB.keys() and B.keys()<=AW.keys() and W.keys()<=AB.keys()
    assert len(A)+len(B)==4*m+2*t and len(W)==3*t

r=Random(843)
for _ in range(2000):
    n=r.randrange(3,15)
    P=[{e:r.randrange(-3,4) for e in combinations(range(n),2) if r.randrange(3)} for k in range(2)]
    check(*map(sym,P),n)
for m,t in [(1,1),(15,2),(15,14),(40,25),(80,50)]:
    counter(m,t)
for i in range(101):
    r=Fraction(i,100)
    a,b,c=r/3,2*r/3,1-r/3
    assert a<= b*c/(b+c)
    assert b+c==1+r/3
print('2,000 signed change checks; 5 explicit all-rotations families; 101 exact shape checks')
