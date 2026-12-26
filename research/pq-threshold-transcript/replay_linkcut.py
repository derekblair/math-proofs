"""Independent rank on literal original variables, exact synthetic controls."""
from collections import Counter
from itertools import combinations,product
from random import Random
from topology_reference import Audit,Cluster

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

def literal(n,d,p,sites,banks,V=None):
    A=[]
    I=set(range(n))if V is None else set(V)
    for (u,v),B in banks.items():
        if u not in I:continue
        assert v is None or v in I
        for i in B:
            r=[0]*(n*d+1);x=sites[i]
            for j in range(d):
                z=pow(x,j+1,p)
                r[u*d+j]=z if v is None else -z
                if v is not None:r[v*d+j]=z
            if v is None:r[-1]=1
            A.append(r)
    return rank([r[:-1]for r in A],p)==rank(A,p)

def components(n,E):
    P=list(range(n))
    def find(x):
        while P[x]!=x:x=P[x]
        return x
    for u,v in E:
        a=find(u);b=find(v)
        assert a!=b
        P[a]=b
    C={}
    for u in range(n):
        C.setdefault(find(u),[]).append(u)
    return P,list(C.values()),find

def verify(A,E,B,sites):
    n,d,p=A.n,A.d,A.p
    _,C,_=components(n,E)
    bits=[]
    for V in C:
        expected=literal(n,d,p,sites,B,V)
        assert all((A.root(u).rows is not None)==expected for u in V)
        bits.append(expected)
    assert A.bad==bits.count(False)
    assert A.private==all(bits)==literal(n,d,p,sites,B)
    A.verify_layout()

rng=Random(976633);reports=Counter()
for i in range(260):
    n=1+i%14;p=(5,7,11)[i%3];d=1+i%3;sites=list(range(1,p))
    A=Audit(n,d,p,sites);B={(u,None):Counter() for u in range(n)};E=set()
    previous=True
    for j in range(55):
        _,C,find=components(n,E)
        L=[(u,v)for u,v in combinations(range(n),2)if find(u)!=find(v)]
        op=rng.randrange(5)
        if op==0 and L:
            u,v=rng.choice(L)
            S=[rng.randrange(len(sites)) for _ in range(rng.randrange(d+3))]
            B[u,v]=Counter(S);E.add((u,v));A.link(u,v,S)
            reports['links']+=1
            reports['marked_link']+=bool(S)
        elif op==1 and E:
            u,v=rng.choice(sorted(E))
            reports['marked_cut']+=bool(B[u,v])
            E.remove((u,v));del B[u,v];A.cut(u,v)
            reports['cuts']+=1
        else:
            u,v=rng.choice(list(B))
            if B[u,v] and rng.randrange(2):
                s=rng.choice(list(B[u,v]));q=-1
            else:
                s=rng.randrange(len(sites));q=1;reports['duplicate_add']+=bool(B[u,v][s])
            B[u,v][s]+=q
            if not B[u,v][s]:del B[u,v][s]
            A.edit(u,v,s,q)
            reports['record_edits']+=1
        verify(A,E,B,sites)
        reports['dense_snapshots']+=1
        reports['restoration']+=int(A.private and not previous)
        reports['privacy_loss']+=int(previous and not A.private)
        previous=A.private
assert all(reports[k]for k in ['links','cuts','marked_link','marked_cut','duplicate_add','restoration','privacy_loss'])
print('260 dynamic forests:',dict(sorted(reports.items())),flush=True)

# Exhaust two disconnected direct banks (each subset of three sites), attach
# every difference subset and cut it again. Both endpoints have a permanent
# dummy leaf even when the original forest is edgeless.
sites=[1,2,3];p=5;d=2;n=2;S=[tuple(i for i in range(3)if b>>i&1)for b in range(8)]
pins=0
for x,y in product(S,repeat=2):
    A=Audit(n,d,p,sites)
    B={(0,None):Counter(x),(1,None):Counter(y)}
    for u,it in enumerate([x,y]):
        for i in it:A.edit(u,None,i,1)
    verify(A,set(),B,sites)
    for z in S:
        B[0,1]=Counter(z);A.link(1,0,z);verify(A,{(0,1)},B,sites)
        del B[0,1];A.cut(1,0);verify(A,set(),B,sites);pins+=2
assert pins==1024
print(pins,'exhaustive two-epoch topology snapshots',flush=True)

# Three-port merge fixture: two path clusters share the middle exposed
# vertex. Test the two-boundary output relation, not just its emptiness.
f=7;d=2;sites=list(range(1,7));A=Audit(3,d,f,sites)
checked=0
for x,y in product(combinations(range(len(sites)),2),repeat=2):
    # Low caps varied: use 0,1,2 differences and subsequent projection.
    x=x[:(x[0]+x[1])%3];y=y[:(y[0]+y[1])%3]
    A.banks[0,1]=Counter(x);A.banks[1,2]=Counter(y)
    P=Cluster((0,1),(0,1));Q=Cluster((1,2),(1,2))
    A.summ(P);A.summ(Q);J=A.join(P,Q,(0,2))
    def allowed(a,b,S):
        return all(sum(pow(sites[i],j+1,f)*(a[j]-b[j])for j in range(d))%f==0 for i in S)
    V=list(product(range(f),repeat=2))
    for i,j in [(0,0),(1,4),(17,23),(31,36),(48,42),(24,4)]:
        a,b=V[i],V[j]
        got=all(sum(t*z for t,z in zip(r,a+b))%f==r[-1] for r in J.rows)
        want=any(allowed(a,w,x)and allowed(w,b,y)for w in V)
        assert got==want
        checked+=1
print(checked,'literal exposed three-vector merge/marginal checks')
