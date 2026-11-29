"""Exact finite verification of vertex-integrity gap/diagonal identities.

Not a general holonomic operator generator: the uniform theorem uses the
constructive complete-diagonal theorem for that preprocessing.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import factorial, comb, prod
from random import Random

def mono(k,c=1):
    return {(0,)*k:Q(c)} if c else {}

def add(*args):
    out=defaultdict(Q)
    for P in args:
        for a,c in P.items():out[a]+=c
    return {a:c for a,c in out.items() if c}

def scale(P,c):return {a:c*v for a,v in P.items() if c*v}

def mul(P,Q_):
    ans=defaultdict(Q)
    for a,u in P.items():
        for b,v in Q_.items():ans[tuple(x+y for x,y in zip(a,b))]+=u*v
    return {a:c for a,c in ans.items() if c}

def powers(P,maxp,k):
    ans=[mono(k)]
    for _ in range(maxp):ans.append(mul(ans[-1],P))
    return ans

def closure(n,E):
    X=[0]*n
    for a,b in E:X[b]|=1<<a
    for b in range(n):
        for a in range(b):
            if X[b]>>a&1:X[b]|=X[a]
    return tuple(X)

def hasse(X):
    return {(a,b) for b,v in enumerate(X) for a in range(b) if (v>>a)&1
            and not any((v>>u)&1 and (X[u]>>a)&1 for u in range(a+1,b))}

def components(V,E):
    V=set(V); out=[]
    A={u:set() for u in V}
    for u,v in E:
        if u in V and v in V:A[u].add(v);A[v].add(u)
    while V:
        c=[min(V)];V.remove(c[0])
        for x in c:
            q=A[x]&V
            c.extend(sorted(q));V-=q
        out.append(tuple(c))
    return tuple(out)

def linear_extension_count(V,E):
    V=tuple(sorted(V))
    I={v:i for i,v in enumerate(V)}
    pred=[0]*len(V)
    for a,b in E:
        if a in I and b in I:pred[I[b]]|=1<<I[a]
    @lru_cache(None)
    def visit(S):
        if S==(1<<len(V))-1:return 1
        return sum(visit(S|1<<i) for i,p in enumerate(pred) if not (S>>i)&1 and not (p&~S))
    return visit(0)

def component_forms(X,E,anchors):
    n=len(X); A={a:i for i,a in enumerate(anchors)}; s=len(A)
    shapes=Counter()
    for C in components(set(range(n))-A.keys(),E):
        F=defaultdict(Q)
        for assignment in product(range(s+1),repeat=len(C)):
            g=dict(zip(C,assignment))
            if any(a in g and b in g and g[a]>g[b] for a,b in E):continue
            if any((a in A and b in g and not A[a]<g[b])
                   or (b in A and a in g and not g[a]<=A[b]) for a,b in E):continue
            V=[tuple(a for a in C if g[a]==j) for j in range(s+1)]
            F[tuple(map(len,V))]+=prod(Q(linear_extension_count(v,E),factorial(len(v))) for v in V)
        shapes[tuple(sorted((a,k) for a,k in F.items() if k))]+=1
    return shapes

def direct_integral(shapes,s):
    P=mono(s+1)
    for items,m in shapes.items():P=mul(P,powers(dict(items),m,s+1)[-1])
    return sum(c*Q(prod(map(factorial,a)),factorial(sum(a)+s)) for a,c in P.items())

def cube_data(s):
    U=mono(s); Y=[]; J=mono(s)
    for i in range(s):
        Xi={tuple(int(q==i) for q in range(s)):Q(1)}
        Y.append(mul(Xi,U))
        comp=add(mono(s),scale(Xi,-1))
        U=mul(U,comp)
        J=mul(J,powers(comp,s-i-1,s)[-1])
    Y.append(U)
    return Y,J

def evalpoly(P,V,s):
    ans=mono(s,0)
    for a,c in P.items():
        w=mono(s,c)
        for p,k in zip(V,a):
            w=mul(w,powers(p,k,s)[-1])
        ans=add(ans,w)
    return ans

def diagonal_terms(forms,beta,count,s):
    V,J=cube_data(s)
    cubes=[add(evalpoly(F,V,s),mono(s,-1)) for F in forms]
    D=max([1]+[p for F in [*cubes,J] for a in F for p in a])
    Js=[{tuple(D-q for q in a):c for a,c in J.items()}]
    for F,b in zip(cubes,beta):
        Qrev={tuple(D-q for q in a):c for a,c in F.items()}
        exp=[scale(R,comb(b,j)) for j,R in enumerate(powers(Qrev,min(b,count),s))]
        out=[{} for j in range(min(count+1,len(Js)+len(exp)-1))]
        for i,P in enumerate(Js):
            for j,Q_ in enumerate(exp):
                if i+j<len(out):out[i+j]=add(out[i+j],mul(P,Q_))
        Js=out
    out=[]
    for j,F in enumerate(Js):
        k=D*(j+1)
        out.append(sum(c*Q(1,prod(k-v+1 for v in a)) for a,c in F.items()
                       if all(0<=v<=k for v in a)))
    return out

def interpol_zero(pairs):
    return sum(y*prod(Q(-z,x-z) for z,_ in pairs if z!=x) for x,y in pairs)

def singular_replay():
    used=0
    for N in [1,2,5,10,31,70,120]:
        M=2*N
        # Both powered forms equal 1+u*y: c_j = choose(beta1+beta2,j)/(j+1).
        # Intentionally choose a valid leading coefficient with a singular target:
        # (beta1-beta2) (j+1)c_j=(beta1-beta2)(beta1+beta2-j+1)c_{j-1}.
        xs=[]
        for z in range(1,2*M+3):
            b1,b2=N+z,N+z*z
            if b1==b2: continue
            val=total=Q(1)
            for j in range(1,M+1):
                val=val*Q((b1-b2)*(b1+b2-j+1),(b1-b2)*(j+1))
                total+=val
            xs.append((z,total))
        assert len(xs)==2*M+1 and interpol_zero(xs)==Q(2**(M+1)-1,M+1)
        used+=len(xs)
    return used

def go():
    rng=Random(17741)
    complete=anchororders=0
    for n in range(1,8):
        for _ in range(24):
            X=closure(n,[(a,b) for b in range(n) for a in range(b) if rng.randrange(3)==0])
            E=hasse(X)
            S=rng.sample(range(n),rng.randrange(min(n,3)+1))
            C=components(set(range(n))-set(S),E)
            if any(len(c)>4 for c in C):continue
            vol=Q(0)
            for A in permutations(S):
                Ix={v:i for i,v in enumerate(A)}
                if any((X[b]>>a)&1 and Ix[a]>Ix[b] for a in S for b in S):continue
                sp=component_forms(X,E,A)
                ds=tuple(sp)
                want=direct_integral(sp,len(S))
                got=sum(diagonal_terms([dict(k) for k in ds],[sp[k] for k in ds],sum(sp.values()),len(S)))
                assert got==want,(X,A,sp,got,want)
                vol+=got
                anchororders+=1
            assert vol*factorial(n)==linear_extension_count(range(n),E)
            complete+=1
    print(complete,'posets;',anchororders,'fixed-anchor integrations checked against direct Dirichlet expansion;')
    print(singular_replay(),'generic evaluations at singular-target fixtures; exact interpolation passed')

if __name__=='__main__':go()
