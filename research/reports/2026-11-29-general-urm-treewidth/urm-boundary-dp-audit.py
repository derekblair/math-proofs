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

def run(n,E):
    active=set();D={((),()):0};maxstates=1
    pos={e:i for i,e in enumerate(E)}
    for v in range(n):
        active.add(v);T={}
        for (A,F),s in D.items():
            A=unpack(A)
            add(T,A,F,s) # v not chosen
            N=len({r for r,m in A.values()}|{key[0] for x,y,key in F})
            for r in range(N+1):
                for tie in (False,True) if r<N else (False,):
                    B={u:(intro_rank(o,r,tie),m) for u,(o,m) in A.items()}
                    B[v]=(r,False)
                    FF=[(x,y,(intro_rank(o,r,tie),m,i)) for x,y,(o,m,i) in F]
                    add(T,B,FF,s)
        D=T
        for u in sorted(active-{v}):
            if (u,v) not in pos:continue
            T={}
            for (A,F),s in D.items():
                A=unpack(A)
                if u not in A or v not in A:
                    add(T,A,F,s);continue
                ru,mu=A[u];rv,mv=A[v]
                for selected in ((False,True) if ru==rv and not mu and not mv else (False,)):
                    B=A.copy()
                    if selected:B[u]=(ru,True);B[v]=(rv,True)
                    FF=list(F)+[(u,v,(min(ru,rv),int(not selected),pos[u,v]))]
                    reduced=compress(n,FF,set(B))
                    if reduced is not None:add(T,B,reduced,s+selected)
            D=T
        for u in sorted(active):
            if any((u,z) in pos for z in range(v+1,n)):continue
            active.remove(u);T={}
            for (A,F),s in D.items():
                A=unpack(A)
                if u not in A:
                    add(T,A,F,s);continue
                if not A[u][1]:continue
                del A[u]
                reduced=compress(n,F,set(A))
                assert reduced is not None
                add(T,A,reduced,s)
            D=T
        maxstates=max(maxstates,len(D))
    assert set(D)=={((),())}
    return D[(),()],maxstates

def exact(n,E):
    out=0
    for S in range(1<<n):
        if S.bit_count()%2:continue
        V=[i for i in range(n) if S>>i&1];I={v:i for i,v in enumerate(V)}
        E0=[(I[a],I[b]) for a,b in E if a in I and b in I]
        if K.matching_count(len(V),E0)==1:out=max(out,len(V)//2)
    return out

R=Random(91722);cases=0;states=0
for n in (1,2,3,4,5,6,7,8,9,10):
 for j in range(16):
    E=[(a,b) for a,b in combinations(range(n),2) if (n<6 or b-a<=3) and R.random()<.55]
    got,m=run(n,E);want=exact(n,E)
    assert got==want,(n,E,got,want)
    states=max(states,m);cases+=1
print(cases,'complete path-order DP checks; max surviving per-stage state count',states)
