"""Independent chronological oracle and sparse high-branch integration."""
from collections import Counter,defaultdict
from itertools import product,combinations
from random import Random
from fractions import Fraction as F
from lazy import masked as core
paths=Counter()

def solve_sparse(A,B,W,X,Y,Z):
    k=0
    while 2**k<max(X,Z) or 4**k<Y:k+=1
    R,p=core(A,B,W,k,max(1,len(A)+len(B)+len(W)))
    paths[p]+=1
    return R

def want_products(R,Q,D=1):
    dl=Counter(i for i,j in Q); dr=Counter(j for i,j in Q)
    W={}; L=set();P=set(); high=set()
    for i,j in Q:
        if dl[i]<=D or dr[j]<=D:
            a,b=R[i],R[j]
            if dl[i]>D:a,b=b,a
            W[i,j]=sum(v*b.get(s,0) for s,v in a.items())
        else:
            high.add((i,j)); W[i,j]=0; L.add(i);P.add(j)
    X=defaultdict(list);Y=defaultdict(list); K=[]
    for i in L:
        for s,v in R[i].items(): X[s].append((i,v))
    for j in P:
        for s,v in R[j].items(): Y[s].append((j,v))
    for s in X.keys()&Y.keys():
        if len(X[s])+len(Y[s])>D:K.append(s)
        else:
            for (i,v),(j,w) in product(X[s],Y[s]):
                if (i,j) in high: W[i,j]+=v*w
    if K:
        left={i:a for a,i in enumerate(sorted(L))}
        right={j:a for a,j in enumerate(sorted(P))}
        A={(left[i],s):v for s,k in enumerate(K) for i,v in X[k]}
        B={(s,right[j]):v for s,k in enumerate(K) for j,v in Y[k]}
        Z=solve_sparse(A,B,{(left[i],right[j]) for i,j in high},len(L),len(K),len(P))
        for i,j in high:W[i,j]+=Z[left[i],right[j]]
    return W

def all_prefix(A,edits):
    # The tree consists only of tagged keys touched by some stored incidence.
    rows=defaultdict(lambda:defaultdict(int))
    for (u,v),d in A.items():
        rows[u,-1,1][v]+=d;rows[v,-1,1][u]+=d
    s=len(edits).bit_length()
    for t,(u,v,d) in enumerate(edits):
        for k in range(s):
            l=1<<k; b=t-t%l
            rows[u,b,l][v]+=d;rows[v,b,l][u]+=d
    Q=set();plans=[]
    for t,(u,v,d) in enumerate(edits):
        cuts=[(-1,1)];a=0
        for k in reversed(range(s)):
            l=1<<k
            if t&l:cuts.append((a,l));a+=l
        plan=[]
        for (a,b),(c,e) in product(cuts,repeat=2):
            q=(u,a,b),(v,c,e)
            Q.add(q);plan.append(q)
        plans.append(plan)
    W=want_products(rows,Q)
    return [d*sum(W[q] for q in S) for (u,v,d),S in zip(edits,plans)]

def oracle(A,U,n):
    A=A.copy()
    def total():
        return sum(A.get((a,b),0)*A.get((a,c),0)*A.get((b,c),0) for a,b,c in combinations(range(n),3))
    v=total();R=[]
    for a,b,d in U:
        A[a,b]=A.get((a,b),0)+d
        u=total();R.append(u-v);v=u
    return R

r=Random(947)
for z in range(64):
    n=6;E=list(combinations(range(n),2))
    A={e:F(r.randrange(-4,5),3) for e in E if r.randrange(2)}
    U=[(*r.choice(E), F(r.randrange(-4,5),5)) for i in range(r.randrange(5,10))]
    assert all_prefix(A,U)==oracle(A,U,n)
assert sum(paths.values())>0 and max(paths)>=1
print('64 independently replayed exact signed chronological cases, heavy masked radix-depth histogram',dict(paths))
