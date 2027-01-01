"""Exact parameterized #LE via coefficient recurrence and generic interpolation."""
from fractions import Fraction as Q
from itertools import combinations,permutations,product
from functools import lru_cache
from math import comb,factorial,prod
from random import Random

def idx(d,s):
    if not d:return [()]
    return [(i,)+a for i in range(s+1) for a in idx(d-1,s-i)]

def sub(a,b):return tuple(x-y for x,y in zip(a,b))

def bump(a,i):
    return a[:i]+(a[i]+1,)+a[i+1:]

def det(A):
    A=[list(map(Q,r)) for r in A];n=len(A);d=Q(1)
    for j in range(n):
        k=next((k for k in range(j,n) if A[k][j]),None)
        if k is None:return Q(0)
        if k!=j:A[j],A[k]=A[k],A[j];d=-d
        s=A[j][j];d*=s
        for k in range(j+1,n):
            p=A[k][j]/s
            if p:
                for u in range(j+1,n):A[k][u]-=p*A[j][u]
    return d

def inverse(A):
    n=len(A);T=[list(map(Q,r))+[Q(i==j) for j in range(n)] for i,r in enumerate(A)]
    for j in range(n):
        k=next((k for k in range(j,n) if T[k][j]),None)
        if k is None:raise ArithmeticError("nongeneric recurrence")
        T[j],T[k]=T[k],T[j];a=T[j][j]
        T[j]=[v/a for v in T[j]]
        for k in range(n):
            if k!=j:
                a=T[k][j]
                if a:T[k]=[u-a*v for u,v in zip(T[k],T[j])]
    return tuple(tuple(r[n:]) for r in T)

def check_generic(D):
    M=len(D);R=len(D[0])
    for h in range(1,min(M,R)+1):
        for T in combinations(range(R),h):
            for I in combinations(range(M),h):
                if not det([[D[i][j] for j in T] for i in I]):return False
            for I in combinations(range(M),h+1):
                if not det([[D[i][j] for j in T]+[1] for i in I]):return False
    return True

def comom(D,N,m=None):
    M=len(D);m=(1,)*M if m is None else tuple(m)
    @lru_cache(None)
    def operators(r,z):
        A=idx(r-1,M);L=idx(r-1,M-1);I={a:i for i,a in enumerate(A)}
        size=M*len(A);MAT=[]
        for k in range(M):
            for a in L:
                row=[0]*size
                row[k*len(A)+I[a]]=1
                for j in range(r-1):row[k*len(A)+I[bump(a,j)]]=-D[k][j]
                MAT.append(row)
        for j in range(r-1):
            for a in L:
                row=[0]*size
                for k in range(M):row[k*len(A)+I[bump(a,j)]]=z[k]*D[k][j]
                MAT.append(row)
        assert len(MAT)==size
        return A,L,I,inverse(MAT)
    @lru_cache(None)
    def target(pop,z):
        if any(a<0 for a in pop):return Q(0)
        r=len(pop)
        if not r:return Q(1)
        if pop[-1]==0:return target(pop[:-1],z)
        A,L,I,W=operators(r,z)
        def setup(q):return target(sub(pop[:-1],q),z)
        def setup_rep(k,q):return target(sub(pop[:-1],q),bump(z,k))
        previous=[setup_rep(k,q) for k in range(M) for q in A]
        for v in range(1,pop[-1]+1):
            G=[sum(z[k]*D[k][r-1]*previous[k*len(A)+i] for k in range(M))/v
               for i in range(len(A))]
            if v==pop[-1]:return G[I[(0,)*(r-1)]]
            rhs=[G[I[a]]+D[k][r-1]*previous[k*len(A)+I[a]] for k in range(M) for a in L]
            rhs += [(pop[j]-a[j])*G[I[a]] for j in range(r-1) for a in L]
            previous=[sum(w*q for w,q in zip(row,rhs) if w and q) for row in W]
        raise AssertionError
    return target(tuple(N),m)

def interp0(values):
    out=Q(0)
    for x,y in values:
        p=Q(1)
        for a,_ in values:
            if a!=x:p*=Q(-a,x-a)
        out+=y*p
    return out

def degenerate_coefficient(D,N):
    if not N:return Q(1)
    M=len(D);R=len(N);B=[[ (i+1)**(j+1) for j in range(R)] for i in range(M)]
    points=[];t=0
    while len(points)<=sum(N):
        t+=1;X=[[D[i][j]+t*B[i][j] for j in range(R)] for i in range(M)]
        if check_generic(X):points.append((t,comom(X,N)))
    return interp0(points)

def closed(n,edges):
    P=[0]*n
    for u,v in edges:P[v]|=1<<u
    for v in range(n):
        for u in range(v):
            if P[v]>>u&1:P[v]|=P[u]
    return P

def hasse(P):
    return [(u,v) for v in range(len(P)) for u in range(v) if (P[v]>>u)&1 and
            not any((P[v]>>w)&1 and (P[w]>>u)&1 for w in range(u+1,v))]

def hasse_vertex_cover(P):
    C=set()
    for u,v in hasse(P):
        if u not in C and v not in C:C.update((u,v))
    return C

def linear_extensions(P,H=None):
    n=len(P);H=tuple(sorted(hasse_vertex_cover(P) if H is None else H))
    assert all(u in H or v in H for u,v in hasse(P))
    A=tuple(v for v in range(n) if v not in H)
    ans=Q(0)
    for order in permutations(H):
        if any(P[v]>>u&1 for i,v in enumerate(order) for u in order[i+1:]):continue
        types={}
        for a in A:
            lo=max((i+1 for i,v in enumerate(order) if P[a]>>v&1),default=0)
            hi=min((i for i,v in enumerate(order) if P[v]>>a&1),default=len(H))
            assert lo<=hi
            types[lo,hi]=types.get((lo,hi),0)+1
        T=tuple(types);N=tuple(types[t] for t in T)
        D=[[int(lo<=j<=hi) for lo,hi in T] for j in range(len(H)+1)]
        ans+=prod(factorial(k) for k in N)*degenerate_coefficient(D,N)
    assert ans.denominator==1
    return ans.numerator

def reference(D,N,m):
    t={tuple(0 for _ in N):Q(1)}
    for k,row in enumerate(D):
        for _ in range(m[k]):
            u={}
            for a in product(*(range(r+1) for r in N)):
                c=t.get(a,Q(0))
                for j in range(len(a)):
                    if a[j]:
                        b=list(a);b[j]-=1
                        c+=row[j]*u[tuple(b)]
                u[a]=c
            t=u
    return t[tuple(N)]

def brute(P):
    n=len(P)
    @lru_cache(None)
    def f(s):
        return 1 if s==(1<<n)-1 else sum(f(s|1<<v) for v in range(n) if not(s>>v&1) and not(P[v]&~s))
    return f(0)

def test():
    r=Random(209);co=0;le=0
    for M,R in [(1,1),(1,3),(2,1),(2,2),(2,3),(3,2),(3,3),(4,3)]:
        D=[[(i+1)**(j+1)+1 for j in range(R)] for i in range(M)]
        if not check_generic(D):D=[[(i+1)**(j+1) for j in range(R)] for i in range(M)]
        assert check_generic(D)
        for _ in range(3):
            t=[r.randrange(3) for _ in range(R)];m=[r.randrange(1,4) for _ in range(M)]
            assert comom(D,t,m)==reference(D,t,m),(D,t,m);co+=1
    controls=[([[1,0],[1,0],[0,1]],[2,2]),([[0,1,1],[1,1,0],[1,0,1]],[1,1,1])]
    for D,N in controls:
        assert degenerate_coefficient(D,N)==reference(D,N,[1]*len(D));co+=1
    for n in range(1,8):
        for _ in range(4):
            H={v for v in r.sample(range(n),min(2,n))}
            E=[(i,j) for i in range(n) for j in range(i+1,n) if (i in H or j in H) and r.randrange(3)==0]
            P=closed(n,E)
            assert all(u in H or v in H for u,v in hasse(P))
            assert linear_extensions(P,H)==brute(P),(P,H);le+=1
    triples=[
        (closed(3,[(0,1),(1,2)]),{1}),
        (closed(6,[(0,2),(1,2),(2,3),(2,4),(2,5)]),{2}),
        (closed(6,[(0,2),(2,3),(1,3),(3,4),(3,5)]),{2,3})
    ]
    for P,H in triples:
        assert any(P[v]>>u&1 for v in range(len(P)) for u in range(v) if u not in H and v not in H)
        assert linear_extensions(P,H)==brute(P);le+=1
    print(co,"exact generic/degenerate coefficient comparisons;",le,"literal #LE comparisons")
if __name__=="__main__":test()
