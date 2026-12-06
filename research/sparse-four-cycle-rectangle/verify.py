from itertools import combinations
from fractions import Fraction as F
from random import Random
from collections import defaultdict
from decimal import Decimal as D, getcontext

def literal(n,ed):
    total=0; co=dict.fromkeys(ed,0)
    for a,b,c,d in combinations(range(n),4):
        for u,v,w,z in ((a,b,c,d),(a,b,d,c),(a,c,b,d)):
            E=[tuple(sorted(e)) for e in ((u,v),(v,w),(w,z),(z,u))]
            if not all(e in ed for e in E):continue
            from math import prod
            total+=prod(ed[e] for e in E)
            for i,e in enumerate(E):
                co[e]+=prod(ed[f] for j,f in enumerate(E) if j!=i)
    return total,co

def solver(n,ed,high,tiny,Dual=F):
    N=[[] for _ in range(n)]
    for u,v in ed:N[u].append(v);N[v].append(u)
    ww={e:Dual(x) for e,x in ed.items()}
    def w(i,j):return ww.get(tuple(sorted((i,j))),0)
    H={i for i in range(n) if len(N[i])>high}
    M={i for i in range(n) if tiny<len(N[i])<=high}
    L=set(range(n))-H-M;U=M|L
    def val(C,edges_sq=False):
        Z=defaultdict(F)
        for k in C:
            for i,j in combinations(sorted(N[k]),2):
                q=w(i,k)*w(k,j)
                Z[i,j]+=q*q if edges_sq else q
        return Z
    def dot(i,j,C,p=1):
        return sum(((w(i,k)*w(k,j))**p for k in C),F(0))
    T1=0;T2=0;T3=0;T4=0;T5=0
    ML=val(L); MM=val(M); Q=val(U,True)
    for i,j in combinations(sorted(H),2):
        S=dot(i,j,H);q=dot(i,j,H,2)
        T1+=(S*S-q)/4
        T3+=S*(ML[i,j]+MM[i,j])
    for i,j in list(Q):
        S=ML[i,j]+MM[i,j];z=(S*S-Q[i,j])/2
        T2+=z/2 if i in U and j in U else z
    for i in M:
        for j in H:
            e=tuple(sorted((i,j)))
            T4+=dot(i,j,H)*(ML[e]+MM[e]/2)
    for x,y in ed:
        if x not in L or y not in L:continue
        for r in N[x]:
            if r not in H:continue
            for s in N[y]:
                if s in H and r!=s:
                    T5+=w(x,y)*w(x,r)*w(y,s)*w(r,s)
    return [T1,T2,T3,T4,T5]

rng=Random(542351)
N=0; seen=[0]*5
for n in (4,5,6):
    keys=list(combinations(range(n),2))
    # all binary graphs through n=5, plus a broad n=6 signed deterministic sample
    msk=range(1<<len(keys)) if n<=5 else [rng.randrange(1<<len(keys)) for _ in range(2000)]
    for m in msk:
        ed={e:F(1) if n<=5 else F(rng.randrange(-3,4)) for i,e in enumerate(keys) if m>>i&1}
        z,_=literal(n,ed)
        for h,t in ((2,1),(3,1),(4,2),(1,0),(3,2)):
            got=solver(n,ed,h,t)
            assert sum(got)==z,(n,ed,h,t,got,z)
            for i,x in enumerate(got):seen[i]+=bool(x)
            N+=1
print('exhaustive and signed count/threshold checks',N,seen)

# Explicit L-L/H-H case with two leaf stubs making both highs >3.
e={(0,1):1,(1,2):1,(2,3):1,(0,3):1,(2,4):1,(2,5):1,(3,6):1,(3,7):1}
assert solver(8,e,3,2)[4]==1
# Signed zero-edge gradient: polynomial value zero, derivative nonzero.
Z={(0,1):0,(1,2):-3,(2,3):2,(0,3):5}
assert literal(4,Z)[1][0,1]==-30
C=0
for _ in range(70):
    n=rng.randrange(4,10)
    ed={e:rng.randrange(-3,4) for e in combinations(range(n),2) if rng.random()<.6}
    _,g=literal(n,ed)
    # Finite differences exact by multilinearity; independently test every edge.
    for k in ed:
        shifted=dict(ed);shifted[k]+=1
        p=sum(solver(n,shifted,3,2));q=sum(solver(n,ed,3,2))
        assert p-q==g[k]
        C+=1
print('signed formal-gradient finite-difference checks',C)

getcontext().prec=90
a=(D(7)-D(19).sqrt())/D(6); rate=1+a
assert D('1.4401835094')<rate<D('1.4401835095')
assert abs((1-a)+(1-a/2)+(1-a)**2/(4*(1-a/2))-rate)<D('1e-78')
assert D('2.25')*(1-a)<rate<D(16)/11
def rect(h,l):return h+l+h*h/(4*l)
q=F(440184,10**6)
assert max(1+q,F(9,4)*(1-q),rect(1-q,1-q/2))==1+q
print('rational certified upper exponent',1+q,'beats same-model',F(16,11))
