"""Polynomial-space exact ATSP for a supplied one-sided typed core.

This variant avoids guessing one type per outside endpoint. It fixes one
physical boundary of each outside path and pins only a spanning tree of type
connections. Use --self-test for comparisons to literal tours.
"""
import argparse
import importlib.util
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from random import Random

_spec=importlib.util.spec_from_file_location(
    'one_sided',Path(__file__).with_name('one-sided-core-tsp.py'))
_mod=importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_mod)
_base=_mod._base


def trees(A):
    if len(A)<=1:
        yield ()
        return
    for E in combinations(tuple(combinations(A,2)),len(A)-1):
        reach={A[0]}
        while True:
            nxt=reach|{x for x,y in E if y in reach}|{y for x,y in E if x in reach}
            if nxt==reach:break
            reach=nxt
        if len(reach)!=len(A):continue
        for flips in product((False,True),repeat=len(E)):
            yield tuple((j,i) if f else (i,j) for (i,j),f in zip(E,flips))


def pins(E,T,M,own,tree):
    comps=[]
    for i,j in tree:
        choices=[(u,None,i,j) for u in M if own[u]==j]
        choices.extend((x,y,i,j) for x in E for y in T)
        comps.append(choices)
    for W in product(*comps):
        mid={}; px={}; py={}; end={}
        for u,y,i,j in W:
            if y is None:
                if u in mid:break
                mid[u]=i
            else:
                if u in px or y in py:break
                px[u]=i;py[y]=j;end[u]=y
        else:
            yield mid,px,py,end


def solve(w,core,own,K,rows=None,cols=None):
    n=len(w)
    if n<=1:return 0
    U=tuple(sorted(set(core)))
    V=tuple(x for x in range(n) if x not in U)
    a=len(K)
    if not a or not all(len(k)==n for k in K):
        raise ValueError('provide arbitrary K[i,v] profiles indexed by label')
    if any(not 0<=own[u]<a for u in U):raise ValueError('invalid row types')
    rows=[0]*n if rows is None else rows
    cols=[0]*n if cols is None else cols
    W=[[None if x==y else w[x][y]-rows[x]-cols[y] for y in range(n)] for x in range(n)]
    if any(W[x][y]!=K[own[x]][y] for x in U for y in U if x!=y):
        raise ValueError('incorrect one-sided decomposition')
    shift=sum(rows)+sum(cols)
    p,m=len(U),len(V)
    if p<=m:return _mod.ordinary(W)+shift
    if not V:
        supply=[sum(own[u]==i for u in U) for i in range(a)]
        active=tuple(i for i in range(a) if supply[i])
        best=None
        for tree in trees(active):
            for mid,_,_,_ in pins((),(),U,own,tree):
                M=[]
                for i in active:
                    M.extend([[K[i][u] if mid.get(u,i)==i else None for u in U]]*supply[i])
                best=_mod.minimum(best,_mod.match(M))
        assert best is not None
        return best+shift

    best=None
    for d in range(1,min(m,p//2)+1):
        for s in range(min(m-d,p-2*d)+1):
            for C in combinations(U,s):
                core_remaining=tuple(u for u in U if u not in C)
                for E in combinations(core_remaining,d):
                    M=tuple(u for u in core_remaining if u not in E)
                    supply=[sum(own[u]==i for u in M) for i in range(a)]
                    active=tuple(i for i in range(a) if supply[i])
                    Wc=[l.copy() for l in W]
                    for e in E:
                        for u in C:Wc[e][u]=None
                    for e in C:
                        for u in C:Wc[e][u]=None
                    X=V+C+E
                    for T in combinations(V,d):
                        for tree in trees(active):
                            for mid,px,py,end in pins(E,T,M,own,tree):
                                roles=[]
                                for i in active:
                                    roles.extend([[K[i][u] if px.get(u,i)==i and mid.get(u,i)==i else None
                                                   for u in core_remaining]]*supply[i])
                                for y in T:
                                    roles.append([W[y][u] if u not in E and u not in mid and py.get(y,own[u])==own[u]
                                                  else None for u in core_remaining])
                                x=_mod.match(roles)
                                if x is None:continue
                                prof=_base.cover_profiles(Wc,X,E,T,dict.fromkeys(E,0),
                                                          dict.fromkeys(T,0),1,1,ends=end)
                                if prof:best=_mod.minimum(best,x+prof[(d,)])
    assert best is not None
    return best+shift


def test():
    rng=Random(0xc8e0e)
    count=0
    for n in range(2,9):
        for p in range(n+1):
            for a in (1,2,3):
                for k in range(5):
                    U=tuple(sorted(rng.sample(range(n),p)))
                    own={u:rng.randrange(a) for u in U}
                    scale=1<<rng.randrange(1,141)
                    K=[[rng.randrange(-scale,scale) for v in range(n)] for i in range(a)]
                    rows=[rng.randrange(-scale,scale) for v in range(n)]
                    cols=[rng.randrange(-scale,scale) for v in range(n)]
                    w=[[rows[x]+cols[y]+K[own[x]][y] if x in own and y in own else
                        rng.randrange(-scale,scale) for y in range(n)] for x in range(n)]
                    assert solve(w,U,own,K,rows,cols)==_mod.literal(w),(n,U,a,k)
                    count+=1
    for B,k,den,c in [(Fraction(1,8),1,10,Fraction(1959,1000)),
                      (Fraction(1,2),1,4,Fraction(79,20)),
                      (Fraction(253,494),253,1000,Fraction(3995,1000))]:
        assert (36/B)**k*(1+B)**(den-k)<c**den
    print(count,'exact signed full tours; three exact base certificates')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--self-test',action='store_true')
    if p.parse_args().self_test:test()
    else:p.print_help()
