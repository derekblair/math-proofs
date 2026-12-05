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

def run(n,E,Vs=None,keep=frozenset(),Ids=None):
    active=set();D={((),(),0):1};maxstates=1
    pos={e:i for i,e in enumerate(E)} if Ids is None else {e:Ids[e] for e in E}
    if Vs is None:Vs=range(n)
    for v in Vs:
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
            if u in keep or any((u,z) in pos for z in range(v+1,n)):continue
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
    return D,maxstates

def exact(n,E):
    out=Counter()
    for S in range(1<<n):
        if S.bit_count()%2:continue
        V=[i for i in range(n) if S>>i&1];I={v:i for i,v in enumerate(V)}
        E0=[(I[a],I[b]) for a,b in E if a in I and b in I]
        if K.matching_count(len(V),E0)==1:out[len(V)//2]+=1
    return out


@lru_cache(None)
def merge(m,n):
    if m==n==0:return (((),()),)
    ret=[]
    for a,b in ((1,0),(0,1),(1,1)):
        if a>m or b>n:continue
        for A,B in merge(m-a,n-b):
            ret.append(((0,)*a+tuple(x+1 for x in A),(0,)*b+tuple(x+1 for x in B)))
    return tuple(ret)

def join(n,D,E):
    out=defaultdict(int);merges=0
    for (A,F,d),s in D.items():
        A=unpack(A);m=len(rs(A,F))
        for (B,G,e),t in E.items():
            B=unpack(B);p=len(rs(B,G))
            if A.keys()!=B.keys() or any(A[x][1] and B[x][1] for x in A):continue
            for L,R in merge(m,p):
                if any(L[A[x][0]]!=R[B[x][0]] for x in A):continue
                A1={x:(L[r],b or B[x][1]) for x,(r,b) in A.items()}
                FF=[(a,b,(L[r],f,i)) for a,b,(r,f,i) in F]+[(a,b,(R[r],f,i)) for a,b,(r,f,i) in G]
                F1=compress(n,FF,set(A1));merges+=1
                if F1 is not None:add(out,A1,F1,d+e,s*t,set(L)|set(R))
    return out,merges

def finalize(D):
    out=Counter()
    for (A,F,d),s in D.items():
        A=unpack(A)
        if all(c for r,c in A.values()):out[d]+=s*(-1)**len(rs(A,F))
    return Counter({d:s for d,s in out.items() if s})

R=Random(9955);merge_count=0;cases=0
for n in range(2,8):
    for j in range(20):
        B=set(R.sample(range(n),R.randrange(0,min(n,4))))
        rest=list(set(range(n))-B);R.shuffle(rest);c=R.randrange(len(rest)+1)
        X=B|set(rest[:c]);Y=B|set(rest[c:])
        E1=[];E2=[]
        for x,y in combinations(range(n),2):
            a,b=x in X and y in X,x in Y and y in Y
            if not (a or b) or R.random()>=.43:continue
            (E1 if a and (not b or R.randrange(2)) else E2).append((x,y))
        E=E1+E2
        Ids={e:i for i,e in enumerate(E)}
        D1,_=run(n,E1,sorted(X),B,Ids)
        D2,_=run(n,E2,sorted(Y),B,Ids)
        K1,m=join(n,D1,D2)
        ans=finalize(K1);want=exact(n,E)
        assert ans==want,(n,E1,E2,B,ans,want)
        cases+=1;merge_count+=m
print(cases,'signed two-child join histograms;',merge_count,'admissible order merges checked')
