"""Exact small path-order DP; preserves forgotten Steiner names/edge IDs for audit only."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from itertools import combinations
from random import Random
K=SourceFileLoader('kruskal',str(Path(__file__).with_name('urm-kruskal-compression-audit.py'))).load_module()
compress=K.compressed

def normalize(A,F,score):
    values=sorted({r for r,m in A.values()}|{key[0] for x,y,key in F})
    rn={v:i for i,v in enumerate(values)}
    AA=tuple(sorted((v,rn[r],m) for v,(r,m) in A.items()))
    FF=tuple(sorted((x,y,(rn[r],m,i)) for x,y,(r,m,i) in F))
    return AA,FF,score

def add(D,A,F,s):
    AA,FF,v=normalize(A,F,s)
    D[AA,FF]=max(D.get((AA,FF),-1),v)

def unpack(A):return {r:(k,i) for r,k,i in A}

def intro_rank(r,n,tie):
    return r if tie or r<n else r+1

from collections import defaultdict,Counter
from functools import lru_cache
from itertools import product

def cohorts(n,E,r):
    H=[(u,v) for u,v in E if min(r[u//2],r[v//2])>=0]
    for q in set(r):
        U={i for i in range(n) if r[i//2]>=q}
        F=[(u,v) for u,v in H if u in U and v in U]
        for i in range(n//2):
            if r[i]!=q:continue
            a,b=2*i,2*i+1
            _,root=K.mk(n)
            join,root=K.mk(n)
            for e in F:
                if e!=(a,b):join(*e)
            if root(a)==root(b):return False
    return True

@lru_cache(None)
def ranks(k):
    return [r for a in range(1,k+1) for r in product(range(a),repeat=k)
            if set(r)==set(range(a))]

def exact_signed():
    N=0;accept=0;zero=0
    for k in (1,2,3,4):
        n=2*k;M=tuple((2*i,2*i+1) for i in range(k));S=[e for e in combinations(range(n),2) if e not in M]
        bitsets=product((0,1),repeat=len(S)) if k<4 else ([R.randrange(2) for _ in S] for z in range(128))
        for on in bitsets:
            E=M+tuple(e for e,b in zip(S,on) if b);s=0
            for r in ranks(k):
                c=cohorts(n,E,r);g=K.survives(n,K.matching_key(E,r))
                assert c==g,(E,r,c,g)
                if c:
                    s+=(-1)**(k+len(set(r)));accept+=1
            x=(K.matching_count(n,E)==1)
            assert s==x,(E,s,x)
            N+=1;zero+=not x
    return N,accept,zero

def rs(A,F):return {r for r,m in A.values()}|{k[0] for a,b,k in F}

def add(D,A,F,s,w,Rold=None):
    values=rs(A,F)
    if Rold is not None:
        assert values<=Rold
        w*=(-1)**len(Rold-values)
    AA,FF,_=normalize(A,F,s)
    D[AA,FF,s]+=w

def run(n,E):
    active=set();D={((),(),0):1};maxstates=1
    pos={e:i for i,e in enumerate(E)}
    for v in range(n):
        active.add(v);T=defaultdict(int)
        for (A,F,s),p in D.items():
            A=unpack(A)
            add(T,A,F,s,p)
            N=len(rs(A,F))
            for r in range(N+1):
                for tie in (False,True) if r<N else (False,):
                    B={u:(intro_rank(o,r,tie),m) for u,(o,m) in A.items()};B[v]=(r,False)
                    FF=[(x,y,(intro_rank(o,r,tie),m,i)) for x,y,(o,m,i) in F]
                    add(T,B,FF,s,p)
        D={k:v for k,v in T.items() if v}
        for u in sorted(active-{v}):
            if (u,v) not in pos:continue
            T=defaultdict(int)
            for (A,F,s),p in D.items():
                A=unpack(A);rr=rs(A,F)
                if u not in A or v not in A:
                    add(T,A,F,s,p);continue
                ru,mu=A[u];rv,mv=A[v]
                for selected in ((False,True) if ru==rv and not mu and not mv else (False,)):
                    B=A.copy()
                    if selected:B[u]=(ru,True);B[v]=(rv,True)
                    FF=list(F)+[(u,v,(min(ru,rv),int(not selected),pos[u,v]))]
                    reduced=compress(n,FF,set(B))
                    if reduced is not None:add(T,B,reduced,s+selected,p*(-1 if selected else 1),rr)
            D={k:v for k,v in T.items() if v}
        for u in sorted(active):
            if any((u,z) in pos for z in range(v+1,n)):continue
            active.remove(u);T=defaultdict(int)
            for (A,F,s),p in D.items():
                A=unpack(A);rr=rs(A,F)
                if u not in A:
                    add(T,A,F,s,p);continue
                if not A[u][1]:continue
                del A[u]
                reduced=compress(n,F,set(A));assert reduced is not None
                add(T,A,reduced,s,p,rr)
            D={k:v for k,v in T.items() if v}
        maxstates=max(maxstates,len(D))
    assert all(A==F==() for A,F,s in D)
    return Counter({s:p for (A,F,s),p in D.items()}),maxstates

def exact(n,E):
    out=Counter()
    for S in range(1<<n):
        if S.bit_count()%2:continue
        V=[i for i in range(n) if S>>i&1];I={v:i for i,v in enumerate(V)}
        E0=[(I[a],I[b]) for a,b in E if a in I and b in I]
        if K.matching_count(len(V),E0)==1:out[len(V)//2]+=1
    return out

R=Random(91722)
print('Cohort exact (graphs, accepted weak orders, nonunique):',exact_signed())
cases=0;states=0
for n in range(1,11):
 for j in range(25):
    E=[(a,b) for a,b in combinations(range(n),2) if (n<6 or b-a<=3) and R.random()<.55]
    got,m=run(n,E);want=exact(n,E)
    assert got==want,(n,E,got,want)
    states=max(states,m);cases+=1
print(cases,'signed path-order DP histogram checks; max surviving per-stage state count',states)
