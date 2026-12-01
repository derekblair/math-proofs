#!/usr/bin/env python3
"""Exact contractible O1/O2 three-octagon collar, with a wholly low rim."""
from itertools import product, combinations
from collections import Counter
from check_c4 import cycles,enough,edges,glue,extensions

def patch(q):
    n=6;G=[set() for _ in range(n)];arcs=[]
    def join(a,b):G[a].add(b);G[b].add(a)
    for i in range(3):join(i,i+3)
    for side in range(2):
        A=[]
        for i in range(3):
            d=q[i] if side==0 else 6-q[i]
            u=3*side+i; v=3*side+(i+1)%3
            seq=[u,*range(n,n+d-1),v]
            n+=d-1;G.extend(set() for _ in range(d-1))
            for a,b in zip(seq,seq[1:]):join(a,b)
            A.append(seq)
        arcs.append(A)
    F=[set(arcs[0][i]+arcs[1][i]) for i in range(3)]
    assert all(len(f)==8 for f in F)
    return G,F,arcs

def options(T,t,inside):
    U=(0,) if t==0 else ((1,) if t==1 else ())
    if T==1 and t==0:U=(0,1,2,3)
    if not inside:return U
    if T==2 and t==0:return U+(4,5)
    if (T==2 and t==1) or (T==1 and t==0):return U+(5,)
    return U

def low_flanks(T,A,M):
    ts=[[sum(M>>x&1 for x in (a,b)) for a,b in zip(seq,seq[1:])] for seq in A]
    opts=[]
    for i in range(3):
        opts.append([w for w in product(*(options(T[i],t,0<j<len(ts[i])-1) for j,t in enumerate(ts[i])))
                     if (T[i]!=2 or w.count(0)<=1) and sum(a>=4 for a in w)<=1
                     and not any(a==b==0 or (a==5 and b not in (0,1)) or (b==5 and a not in (0,1)) for a,b in zip(w,w[1:]))])
    for W in product(*opts):
        if all(W[i-1][-1]==W[i][0] and
               not (W[i][0]==1 and ts[i-1][-1]==ts[i][0]==1 and not (M>>A[i][0]&1))
               for i in range(3)):
            yield W

def detour(G,T,A,W,M):
    E=edges(A);o=T.index(1) if 1 in T else None
    for i in range(3):
        if T[i]!=2:continue
        for h,e in enumerate(E[i]):
            if W[i][h]!=1:continue
            marks=[x for x in e if M>>x&1]
            assert len(marks)==1
            if marks[0]<6:continue
            if o is None:opts=[None]
            else:
                forced=[k for k,f in enumerate(E[o]) if set(e)&set(f)]
                if forced:
                    assert len(forced)==1 and W[o][forced[0]]==1
                    opts=[E[o][forced[0]]]
                else:
                    opts=[None]+[f for k,f in enumerate(E[o])
                                if W[o][k]==1 and not any(M>>x&1 for x in f)]
            if all(glue(G,ps,M) for f in opts for ps in extensions(e,f)):
                return True
    return False

if __name__=='__main__':
    stats=Counter();out=[]
    for q in product(range(1,6),repeat=3):
        if not (6<=sum(q)<=12):continue
        G,F,A=patch(q); C=cycles(G)
        Fmask=[sum(1<<x for x in S) for S in F]
        for s in product((0,1,2),repeat=3):
            R=sum(1<<(i+(s[i]-1)*3) for i in range(3) if s[i])
            for T in ((2,2,2),(1,2,2),(2,1,2),(2,2,1)):
                if any(T[i]+T[i-1]-bool(s[i])<3 for i in range(3)):continue
                if any(T[i]<(R&Fmask[i]).bit_count() for i in range(3)):continue
                cols=[[sum(1<<x for x in seq) for seq in combinations(
                    sorted(F[i]-set(range(6))), T[i]-(R&Fmask[i]).bit_count())]
                    for i in range(3)]
                for x in product(*cols):
                    M=R|sum(x);stats['marks']+=1
                    if any(enough(d,(S&M).bit_count()) for d,S in C):continue
                    stats['bare']+=1
                    for side in (0,1):
                        for W in low_flanks(T,A[side],M):
                            stats['flank']+=1
                            if not detour(G,T,A[side],W,M):stats['unresolved']+=1;out.append((q,T,M,side,W))
    assert [stats[x] for x in ('marks','bare','flank','unresolved')]==[189840,1368,6132,0]
    print("C3: 189840 marked annuli, 1368 bare survivors, 6132 low assignments, 0 unresolved")
