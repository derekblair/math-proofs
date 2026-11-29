"""Exact polynomial-space ATSP given a min-plus factorization on a core.

A None factor is forbidden. Explicit tour weights themselves are finite,
signed binary integers. Run --self-test for literal comparisons.
"""
from itertools import combinations,product
from pathlib import Path
from random import Random
import importlib.util

_spec=importlib.util.spec_from_file_location('hybrid',Path(__file__).with_name('one-sided-hybrid-tsp.py'))
_hy=importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_hy)
_base=_hy._base
_mod=_hy._mod


def flow(nodecount, edges, fixed):
    """Minimum-cost bounded integral circulation, fixed arcs have unit flow."""
    src=nodecount; sink=src+1; N=sink+1
    R=[[] for _ in range(N)]
    load=[0]*nodecount
    def arc(x,y,cap,c):
        R[x].append([y,len(R[y]),cap,c])
        R[y].append([x,len(R[x])-1,0,-c])
    for x,y in fixed:
        load[y]+=1;load[x]-=1
    req=0
    for u,g in enumerate(load):
        if g>0:arc(src,u,g,0);req+=g
        if g<0:arc(u,sink,-g,0)
    for x,y,c in edges:arc(x,y,1,c)
    total=0
    while req:
        dist=[None]*N;pred=[None]*N;dist[src]=0
        for _ in range(N-1):
            changed=False
            for x in range(N):
                if dist[x] is None:continue
                for e,(y,rev,cap,c) in enumerate(R[x]):
                    if cap and (dist[y] is None or dist[x]+c<dist[y]):
                        dist[y]=dist[x]+c;pred[y]=(x,e);changed=True
            if not changed:break
        if dist[sink] is None:return None
        y=sink;cap=req;P=[]
        while y!=src:
            x,e=pred[y];P.append((x,e))
            cap=min(cap,R[x][e][2]);y=x
        for x,e in P:
            y,rev,_,_=R[x][e]
            R[x][e][2]-=cap;R[y][rev][2]+=cap
        req-=cap;total+=cap*dist[sink]
    return total


def witnesses(tree,M,E,T):
    options=tuple([(None,None,u,i,j) for u in M]+
                  [(x,y,u,i,j) for x in E for y in T for u in M] for i,j in tree)
    for picked in product(*options):
        inport={};outport={};pair={};Y={};Yrev={};mid=set()
        for x,y,u,i,j in picked:
            if x is None:
                if u in mid or u in Yrev:break
                mid.add(u);inport[u]=i;outport[u]=j
            else:
                if x in pair or y in Y or u in Yrev or u in mid:break
                pair[x]=y;Y[y]=u;Yrev[u]=y;inport[x]=i;outport[u]=j
        else:
            yield inport,outport,pair,Y,Yrev,mid


def assign(W,F,K,A,E,T,M,pin):
    inport,outport,_,Y,Yrev,mid=pin
    fresh=iter(range(len(A)+2*(len(E)+len(M))+len(T)+1))
    ports={i:next(fresh) for i in A}
    slots={y:next(fresh) for y in T}
    L=tuple(E)+tuple(M)
    enter={u:next(fresh) for u in L}
    leave={u:next(fresh) for u in L}
    reservoir=next(fresh)
    fixed=[(enter[u],leave[u]) for u in L]+[(reservoir,slots[y]) for y in T]
    price=[];zero=[]
    for u in L:
        if u not in Yrev:
            for i in A:
                if K[i][u] is not None and inport.get(u,i)==i:
                    price.append((ports[i],enter[u],K[i][u]))
        if u in E:
            zero.append((leave[u],reservoir,0))
        else:
            for i in A:
                if F[u][i] is not None and outport.get(u,i)==i:
                    price.append((leave[u],ports[i],F[u][i]))
    for y in T:
        for u in M:
            if u not in mid and Y.get(y,u)==u and Yrev.get(u,y)==y:
                price.append((slots[y],enter[u],W[y][u]))
    shift=max(0,-min((c for x,y,c in price),default=0))
    shifted=[(x,y,c+shift) for x,y,c in price]+zero
    cost=flow(reservoir+1,shifted,fixed)
    return None if cost is None else cost-(2*len(L)-len(T))*shift


def solve(w,core,F,K,rows=None,cols=None):
    n=len(w)
    if n<=1:return 0
    U=tuple(sorted(set(core)))
    V=tuple(x for x in range(n) if x not in U)
    a=len(K)
    if not a or not all(len(line)==n for line in K) or len(F)!=n or not all(len(line)==a for line in F):
        raise ValueError('supply an n×a left and a×n right factor table')
    rows=[0]*n if rows is None else rows
    cols=[0]*n if cols is None else cols
    W=[[None if x==y else w[x][y]-rows[x]-cols[y] for y in range(n)] for x in range(n)]
    for u in U:
        for v in U:
            if u==v:continue
            z=min((F[u][i]+K[i][v] for i in range(a) if F[u][i] is not None and K[i][v] is not None),default=None)
            if z!=W[u][v]:raise ValueError('invalid supplied min-plus factorization')
    shift=sum(rows)+sum(cols)
    p,m=len(U),len(V)
    if p<=m:return _mod.ordinary(W)+shift
    best=None
    if not V:
        for q in range(1,a+1):
            for A in combinations(range(a),q):
                for tree in _hy.trees(A):
                    for pin in witnesses(tree,U,(),()):
                        best=_mod.minimum(best,assign(W,F,K,A,(),(),U,pin))
        assert best is not None
        return best+shift

    for d in range(1,min(m,p//2)+1):
        for s in range(min(m-d,p-2*d)+1):
            for C in combinations(U,s):
                rest=tuple(u for u in U if u not in C)
                for E in combinations(rest,d):
                    M=tuple(u for u in rest if u not in E)
                    X=V+C+E
                    Wc=[line.copy() for line in W]
                    for x in E+C:
                        for y in C:Wc[x][y]=None
                    for T in combinations(V,d):
                        for q in range(1,min(a,len(rest)-d)+1):
                            for A in combinations(range(a),q):
                                for tree in _hy.trees(A):
                                    for pin in witnesses(tree,M,E,T):
                                        x=assign(W,F,K,A,E,T,M,pin)
                                        if x is None:continue
                                        D=_base.cover_profiles(Wc,X,E,T,dict.fromkeys(E,0),
                                                               dict.fromkeys(T,0),1,1,ends=pin[2])
                                        if D:best=_mod.minimum(best,x+D[(d,)])
    assert best is not None
    return best+shift


def test():
    rng=Random(0xf321f)
    counter=0
    for n in range(2,8):
        for p in range(n+1):
            for a in (1,2,3):
                for kind in range(5):
                    U=tuple(sorted(rng.sample(range(n),p)))
                    scale=1<<rng.randrange(1,137)
                    F=[[rng.randrange(-scale,scale) if i==0 or kind%2 or rng.randrange(3) else None
                        for i in range(a)] for u in range(n)]
                    K=[[rng.randrange(-scale,scale) if i==0 or kind%2 or rng.randrange(3) else None
                        for u in range(n)] for i in range(a)]
                    rows=[rng.randrange(-scale,scale) for u in range(n)]
                    cols=[rng.randrange(-scale,scale) for u in range(n)]
                    w=[[rows[x]+cols[y]+min(F[x][i]+K[i][y] for i in range(a)
                                            if F[x][i] is not None and K[i][y] is not None)
                        if x in U and y in U else rng.randrange(-scale,scale)
                        for y in range(n)] for x in range(n)]
                    assert solve(w,U,F,K,rows,cols)==_mod.literal(w),(n,p,a,kind,U,w,F,K)
                    counter+=1
    # A connected branch can overpay its chosen factor; the optimum must not.
    w=[[0,0],[0,0]]
    F=[[0,10],[0,10]];K=[[0,0],[0,0]]
    empty=({}, {}, {}, {}, {}, set())
    assert assign(w,F,K,(1,),(),(),(0,1),empty)==20 and solve(w,(0,1),F,K)==0
    # Cheapest unconstrained port circulation splits into two disjoint cycles.
    F=[[0,20],[0,20],[20,0],[20,0]]
    K=[[0,0,20,20],[20,20,0,0]]
    w=[[0 if x//2==y//2 else 20 for y in range(4)] for x in range(4)]
    assert assign(w,F,K,(0,1),(),(),tuple(range(4)),empty)==0
    assert solve(w,tuple(range(4)),F,K)==_mod.literal(w)==40
    print(counter,'literal signed/forbidden-factor tours; deliberate overpricing and disconnected controls')


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--self-test',action='store_true')
    if p.parse_args().self_test:test()
    else:p.print_help()
