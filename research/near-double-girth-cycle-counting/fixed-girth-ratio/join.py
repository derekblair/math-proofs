"""Exact controls for projected-fiber pair-key joins and cross-seam masks."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import isqrt, prod
from random import Random

def make(roles,n):
    P=list(combinations(range(roles),2))
    return [tuple(x for x,e in enumerate(P) if i in e) for i in range(roles)], P

def pairkey(scope1,row1,scope2,row2):
    T=dict(zip(scope1,row1));Q=dict(zip(scope2,row2))
    if any(v!=Q[x] for x,v in T.items() if x in Q):return None
    T.update(Q)
    return tuple(sorted(T.items()))

def literal(S,R):
    # Independent row enumeration, not the projected-fiber algorithm.
    env={};ans=0
    def rec(j,weight):
        nonlocal ans
        if j==len(S):
            ans+=weight;return
        for p,w in R[j].items():
            q=dict(zip(S[j],p))
            if any(x in env and env[x]!=v for x,v in q.items()):continue
            keys=q.keys()-env.keys();env.update(q)
            rec(j+1,weight*w)
            for x in keys:env.pop(x)
    rec(0,1)
    return ans

def trie_join(S,R,stats):
    if not all(R):return 0
    U=sorted({x for s in S for x in s})
    assert all(sum(x in s for s in S)==2 for x in U)
    # Exact rational AGM squared bound; no floating roots.
    bound=isqrt(prod(len(a) for a in R))
    fibers=[]
    for J,A in zip(S,R):
        F=[defaultdict(set) for x in J]
        for row in A:
            for i in range(len(row)):F[i][row[:i]].add(row[i])
        fibers.append(F)
    work=Counter();ans=0
    prefix=[() for _ in R]
    def rec(v,w):
        nonlocal ans
        if v==len(U):
            work[v]+=1
            ans+=prod(R[j][prefix[j]] for j in range(len(S)))
            return
        x=U[v];i,j=[i for i,s in enumerate(S) if x in s]
        A=fibers[i][len(prefix[i])].get(prefix[i],())
        B=fibers[j][len(prefix[j])].get(prefix[j],())
        assert A and B
        if len(A)>len(B):A,B=B,A
        work[v]+=len(A)
        for u in A:
            if u not in B:continue
            xi,xj=prefix[i],prefix[j]
            prefix[i]+= (u,);prefix[j]+=(u,)
            rec(v+1,w)
            prefix[i],prefix[j]=xi,xj
    rec(0,1)
    assert all(w<=bound for w in work.values())
    stats['AGM-depth-checks']+=len(work);stats['AGM-join-calls']+=1
    return ans

def merge(S,R,i,j,e,limit,stat):
    other=[x for x in range(len(S)) if x not in (i,j)]
    U=tuple(sorted((set(S[i])|set(S[j]))-{e}))
    V=defaultdict(int); F=defaultdict(list);ie=S[i].index(e);je=S[j].index(e)
    for t,b in R[j].items():F[t[je]].append((t,b))
    total=0
    for q,a in R[i].items():
        for p,b in F[q[ie]]:
            d=dict(zip(S[i],q));d.update(zip(S[j],p))
            V[tuple(d[x] for x in U)]+=a*b
            total+=1
    assert total<=limit
    stat['merge-row-checks']+=total
    return ([S[x] for x in other]+[U],
            [R[x] for x in other]+[{u:v for u,v in V.items() if v}])

def cross(S,R,E,limit,stats):
    assert len(R)%2==0
    cross=[i for i,(u,v) in enumerate(E) if u//2!=v//2]
    keep={};orig=[]
    for i,J in enumerate(S):orig.append({v:Counter(t[J.index(v)] for t in R[i]) for v in J})
    for p in cross:
        i,j=E[p]
        keep[p]={t for t in orig[i][p].keys()&orig[j][p].keys()
                  if orig[i][p][t]>limit[i] and orig[j][p][t]>limit[j]}
        assert len(keep[p])<= min(len(R[i])//(limit[i]+1),len(R[j])//(limit[j]+1))
        stats['heavy-domain-checks']+=1
    out=0
    for q,e in enumerate(cross):
        requirements={p:True for p in cross[:q]}
        requirements[e]=False
        A=[{k:v for k,v in R[i].items() if all(
                (u in keep[p])==requirements[p] for p,u in zip(S[i],k) if p in requirements)}
           for i in range(len(S))]
        if not all(A):continue
        i,j=E[e];cap=len(R[i])*limit[j]+len(R[j])*limit[i]
        B,C=merge(S,A,i,j,e,cap,stats)
        out+=trie_join(B,C,stats);stats['light-seam-branches']+=1
    # All heavy: loop over the small external port domains, then
    # do one independent within-pair dot per matched pair.
    under=0
    for v in product(*(keep[p] for p in cross)):
        D=dict(zip(cross,v));total=1
        for i in range(0,len(S),2):
            j=i+1;e=E.index((i,j));t=[]
            for a in [i,j]:
                X={}
                for x,b in R[a].items():
                    if all(p==e or D[p]==y for p,y in zip(S[a],x)):
                        X[x[S[a].index(e)]]=b
                t.append(X)
            total*=sum(x*t[1].get(y,0) for y,x in t[0].items())
        under+=total;stats['all-cross-heavy-assignments']+=1
    return out+under

rng=Random(50931);stats=Counter()
for r in (4,6,8,10):
 S,E=make(r,0);D=len(E)
 for rep in range(90):
    # Sparse signed instances anchored by full assignments, plus
    # independent noise. Singleton cross fixtures force the last branch.
    A=[defaultdict(int) for _ in range(r)]
    for k in range(4):
        q=[rng.randrange(1+(rep%3==1)) for e in E]
        for i,s in enumerate(S):
            p=tuple(q[t] for t in s)
            A[i][p]+=rng.choice((-3,-2,1,4))
    for i,s in enumerate(S):
        for k in range(4):
            p=tuple(rng.randrange(3) for t in s);A[i][p]+=rng.choice((-2,1,3))
    R=[{p:w for p,w in c.items() if w} for c in A]
    answer=literal(S,R)
    assert trie_join(S,R,stats)==answer
    limit=[len(R[i])//2 if r>=6 else rng.randrange(2) for i in range(r)]
    assert cross(S,R,E,limit,stats)==answer
assert stats['all-cross-heavy-assignments'] and stats['light-seam-branches']
print('PASS 360 signed joins with 4/6/8/10 roles, projected-fiber and disjoint cross-seam checks:',dict(sorted(stats.items())))
