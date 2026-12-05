"""Independent literal original-column controls for the dynamic path backend."""
from collections import Counter
from itertools import combinations
from random import Random
from path_backend import Audit

def rank(A,p):
    P={}
    for col in zip(*A):
        r=[x%p for x in col]
        while any(r):
            i=next(i for i,v in enumerate(r)if v)
            if i not in P:
                inv=pow(r[i],-1,p);P[i]=[inv*x%p for x in r];break
            a=r[i];r=[(u-a*v)%p for u,v in zip(r,P[i])]
    return len(P)

def literal(n,d,p,sites,B,V=None):
    A=[];I=set(range(n))if V is None else set(V)
    for (u,v),S in B.items():
        if u not in I:continue
        assert v is None or v in I
        for i in S:
            x=sites[i];r=[0]*(n*d+1)
            for j in range(d):
                z=pow(x,j+1,p)
                r[u*d+j]=z if v is None else -z
                if v is not None:r[v*d+j]=z
            if v is None:r[-1]=1
            A.append(r)
    return rank(A,p)==rank([r[:-1]for r in A],p)

def info(n,E):
    P=list(range(n));D=[0]*n
    def find(x):
        while P[x]!=x:x=P[x]
        return x
    for u,v in E:
        a=find(u);b=find(v);assert a!=b
        P[a]=b;D[u]+=1;D[v]+=1
    C={}
    assert max(D)<3
    for u in range(n):C.setdefault(find(u),[]).append(u)
    return D,find,C

def verify(A,E,B,sites):
    n,d,p=A.T,A.d,A.p
    _,_,C=info(n,E)
    flags=[]
    for V in C.values():
        R=A.chain(A.nodes[V[0]])[-1]
        expected=literal(n,d,p,sites,B,V)
        assert (R.summary[2] is not None)==expected
        seen=[]
        def walk(n,par):
            assert n.parent is par
            A.push(n)
            l=walk(n.left,n)if n.left else []
            r=walk(n.right,n)if n.right else []
            assert n.n==len(l)+len(r)+1
            assert (not n.left or n.key<=n.left.key) and (not n.right or n.key<=n.right.key)
            return l+[(n.a,n.b)]+r
        I=walk(R,None)
        assert all(b==c for (a,b),(c,e) in zip(I,I[1:]))
        assert len(I)==2*len(V)-1 and set(u for u,v in I if u==v)==set(V)
        assert all((u==v)==(i%2==0) for i,(u,v) in enumerate(I))
        flags.append(expected)
    assert A.bad==flags.count(False) and A.private==literal(n,d,p,sites,B)

rng=Random(447239);rep=Counter()
for i in range(240):
    n=2+i%14;p=(5,7,11)[i%3];d=1+i%3;sites=list(range(1,p))
    A=Audit(n,d,p,sites,seed=i);B={(u,None):Counter()for u in range(n)};E=set()
    prior=True
    for j in range(58):
        D,find,C=info(n,E)
        L=[(u,v)for u,v in combinations(range(n),2) if D[u]<2 and D[v]<2 and find(u)!=find(v)]
        op=rng.randrange(4)
        if op==0 and L:
            u,v=rng.choice(L);S=[rng.randrange(len(sites))for _ in range(rng.randrange(d+3))]
            a,b=(u,v)if rng.randrange(2)else(v,u)
            ca=A.chain(A.nodes[a])[-1];cb=A.chain(A.nodes[b])[-1]
            rep['reversed_links']+=int(ca.summary[1]!=a)+int(cb.summary[0]!=b)
            B[u,v]=Counter(S);E.add((u,v));A.link(a,b,S);rep['links']+=1
        elif op==1 and E:
            u,v=rng.choice(sorted(E));E.remove((u,v));del B[u,v];A.cut(v,u);rep['cuts']+=1
        else:
            u,v=rng.choice(list(B));S=B[u,v]
            if S and rng.randrange(2):x=rng.choice(list(S));dt=-1
            else:x=rng.randrange(len(sites));dt=1;rep['duplicate_insertions']+=bool(S[x])
            S[x]+=dt
            if not S[x]:del S[x]
            A.edit(u,v,x,dt);rep['row_edits']+=1
        verify(A,E,B,sites);rep['rank_snapshots']+=1
        rep['unsafe_to_safe']+=int(not prior and A.private)
        prior=A.private
assert all(rep[k] for k in ('reversed_links','duplicate_insertions','unsafe_to_safe','links','cuts'))
print('240 path forests:',dict(sorted(rep.items())),flush=True)

n=4096;A=Audit(n,2,7,[1,2,3,4],seed=89123)
for i in range(n-1):A.link(i,i+1,[0,1])
assert A.private
A.edit(0,None,0,1);A.edit(0,None,1,1)
A.edit(n-1,None,0,1);A.edit(n-1,None,2,1)
assert not A.private
for i in [1,2048,1024,4088,256,333,0,4094]*8:
    assert A.cut(i+1,i)
    assert not A.link(i+1,i,[0,1])
assert A.edit(n-1,None,2,-1)
print('4096 epoch path; 128 analytic cut/link transitions, plus endpoint record checks')
