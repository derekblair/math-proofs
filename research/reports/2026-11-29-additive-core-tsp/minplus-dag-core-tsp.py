"""Exact directed TSP with a supplied min-plus factor plus a cheap DAG core."""
from itertools import combinations, permutations
from pathlib import Path
from random import Random
from fractions import Fraction
import importlib.util

_spec=importlib.util.spec_from_file_location('factor_core',Path(__file__).with_name('minplus-factor-core-tsp.py'))
_factor=importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_factor)
_base=_factor._base
_mod=_factor._mod
_hy=_factor._hy


def dag_depth(U,extra):
    succ={u:[] for u in U}
    count=dict.fromkeys(U,0)
    depth=dict.fromkeys(U,0)
    for x,y in extra:
        if x not in count or y not in count:raise ValueError('overlay is internal to the core')
        succ[x].append(y);count[y]+=1
    Q=[u for u in U if not count[u]]
    for u in Q:
        for v in succ[u]:
            depth[v]=max(depth[v],1+depth[u])
            count[v]-=1
            if count[v]==0:Q.append(v)
    if len(Q)!=len(U):raise ValueError('overlay must be acyclic')
    return max(depth.values(),default=0)


def witness_pins(A,E,T,tree,extra,F,K):
    S=set(A); succ={x:[] for x in A}
    for x,y in extra:
        if x in S and y in S:succ[x].append(y)

    def chains(rem):
        def grow(last,pre):
            yield pre
            for nxt in succ[last]:
                if nxt in rem:yield from grow(nxt,pre+(nxt,))
        for x in sorted(rem):yield from grow(x,(x,))

    def rec(k,unused,ex,ts,pred,next_,pairs):
        if k==len(tree):
            yield pred,next_,pairs
            return
        i,j=tree[k]
        for Q in chains(unused):
            if F[Q[-1]][j] is None:continue
            more_pred={v:('d',u) for u,v in zip(Q,Q[1:])}
            more_next={u:('d',v) for u,v in zip(Q,Q[1:])}
            more_next[Q[-1]]=('p',j)
            rem=unused-set(Q)
            if K[i][Q[0]] is not None:
                yield from rec(k+1,rem,ex,ts,{**pred,**more_pred,Q[0]:('p',i)},
                               {**next_,**more_next},pairs)
            for x in ex:
                if K[i][x] is None:continue
                for y in ts:
                    yield from rec(k+1,rem,tuple(v for v in ex if v!=x),
                                   tuple(v for v in ts if v!=y),
                                   {**pred,**more_pred,Q[0]:('t',y),x:('p',i)},
                                   {**next_,**more_next},{**pairs,x:y})
    yield from rec(0,S,tuple(E),tuple(T),{},{},{})


def solve_flow(W,F,K,ports,E,T,A,pin,extra):
    pred,next_,_=pin
    L=tuple(E)+tuple(A)
    free=iter(range(len(ports)+len(T)+2*len(L)+1))
    P={i:next(free) for i in ports}
    Q={y:next(free) for y in T}
    I={u:next(free) for u in L}
    O={u:next(free) for u in L}
    Z=next(free)
    fixed=[(I[u],O[u]) for u in L]+[(Z,Q[y]) for y in T]
    priced=[];plain=[(O[e],Z,0) for e in E]
    for u in L:
        for i in ports:
            if K[i][u] is not None and pred.get(u,('p',i))==('p',i):
                priced.append((P[i],I[u],K[i][u],1))
    for u in A:
        for i in ports:
            if F[u][i] is not None and next_.get(u,('p',i))==('p',i):
                priced.append((O[u],P[i],F[u][i],1))
        for y in T:
            if pred.get(u,('t',y))==('t',y):
                priced.append((Q[y],I[u],W[y][u],1))
    Aset=set(A)
    for (x,y),c in extra.items():
        if x in Aset and y in Aset and next_.get(x,('d',y))==('d',y) and pred.get(y,('d',x))==('d',x):
            priced.append((O[x],I[y],c,2))
    shift=max(0,-min((q for x,y,q,u in priced),default=0))
    z=_factor.flow(Z+1,plain+[(x,y,c+u*shift) for x,y,c,u in priced],fixed)
    return None if z is None else z-(2*len(L)-len(T))*shift


def solve(w,core,F,K,extra,rows=None,cols=None):
    n=len(w)
    if n<=1:return 0
    U=tuple(sorted(set(core)))
    R=tuple(u for u in range(n) if u not in U)
    depth=dag_depth(U,extra)
    a=len(K)
    if a<1 or not all(len(k)==n for k in K) or len(F)!=n or not all(len(x)==a for x in F):
        raise ValueError('supply n×a left and a×n right factor tables')
    rows=[0]*n if rows is None else rows
    cols=[0]*n if cols is None else cols
    W=[[None if x==y else w[x][y]-rows[x]-cols[y] for y in range(n)] for x in range(n)]
    for x in U:
        for y in U:
            if x==y:continue
            opts=[F[x][i]+K[i][y] for i in range(a) if F[x][i] is not None and K[i][y] is not None]
            if (x,y) in extra:opts.append(extra[x,y])
            if not opts or min(opts)!=W[x][y]:raise ValueError('incorrect supplied decomposition')
    p,m=len(U),len(R)
    shift=sum(rows)+sum(cols)
    if p<=(depth+1)*m:return _mod.ordinary(W)+shift
    best=None
    if not R:
        for k in range(1,min(a,p)+1):
            for ports in combinations(range(a),k):
                for tree in _hy.trees(ports):
                    for pin in witness_pins(U,(),(),tree,extra,F,K):
                        best=_mod.minimum(best,solve_flow(W,F,K,ports,(),(),U,pin,extra))
        assert best is not None
        return best+shift
    for d in range(1,m+1):
        for s in range(min((depth+1)*m-d,p-2*d)+1):
            for C in combinations(U,s):
                rem=tuple(u for u in U if u not in C)
                for E in combinations(rem,d):
                    A=tuple(u for u in rem if u not in E)
                    X=R+C+E
                    Wc=[line.copy() for line in W]
                    for x in E+C:
                        for y in C:Wc[x][y]=extra.get((x,y))
                    for T in combinations(R,d):
                        for k in range(1,min(a,len(rem)-d)+1):
                            for ports in combinations(range(a),k):
                                for tree in _hy.trees(ports):
                                    for pin in witness_pins(A,E,T,tree,extra,F,K):
                                        z=solve_flow(W,F,K,ports,E,T,A,pin,extra)
                                        if z is None:continue
                                        Q=_base.cover_profiles(Wc,X,E,T,dict.fromkeys(E,0),
                                                               dict.fromkeys(T,0),1,1,ends=pin[2])
                                        if Q:best=_mod.minimum(best,z+Q[(d,)])
    assert best is not None
    return best+shift


def test():
    rng=Random(0xae320)
    count=0;deep=0;fast=0
    for n in range(2,8):
        for m in range(n+1):
            for a in (1,2,3):
                for kind in range(5):
                    U=tuple(sorted(rng.sample(range(n),n-m)))
                    # Try depth 0, one/two ordered layers, and arbitrary topological DAGs.
                    layers=sorted(rng.randrange(1+kind//2) for u in U) if kind<4 else list(range(len(U)))
                    B=1<<rng.randrange(1,105)
                    extra={(x,y):rng.randrange(-B,B) for i,x in enumerate(U) for j,y in enumerate(U)
                           if layers[i]<layers[j] and rng.random()<0.7}
                    depth=dag_depth(U,extra)
                    F=[[rng.randrange(-B,B) for i in range(a)] for u in range(n)]
                    K=[[rng.randrange(-B,B) for u in range(n)] for i in range(a)]
                    f=[rng.randrange(-B,B) for u in range(n)];g=[rng.randrange(-B,B) for u in range(n)]
                    W=[[f[x]+g[y]+min([F[x][i]+K[i][y] for i in range(a)]+
                                        ([extra[x,y]] if (x,y) in extra else []))
                        if x in U and y in U else rng.randrange(-B,B) for y in range(n)] for x in range(n)]
                    assert solve(W,U,F,K,extra,f,g)==_mod.literal(W),(n,m,a,kind,U,depth)
                    count+=1
                    fast+=len(U)>(depth+1)*m and m>0
                    deep+=depth>=2 and len(U)>(depth+1)*m
    A=Fraction(14872,75)
    assert (A/Fraction(6,11)**2)**3*Fraction(17,11)**17<Fraction(384,100)**20
    assert (A/Fraction(6,41)**2)**3*Fraction(47,41)**47<Fraction(1967,1000)**50
    print(count,'literal signed tours;',fast,'positive-outside overlay hybrid;',deep,'deep hybrids; exact bases')


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--self-test',action='store_true')
    if p.parse_args().self_test:test()
    else:p.print_help()
