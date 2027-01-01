#!/usr/bin/env python3
"""Explicit signed extrema DP on a directed Hasse labelled cut tree."""
from collections import defaultdict
from functools import lru_cache
from importlib.machinery import SourceFileLoader
from itertools import combinations
from pathlib import Path
from random import Random
from sys import argv

H=SourceFileLoader('dir_profiles',str(Path(__file__).with_name('directed_hasse_profile_replay.py'))).load_module()


@lru_cache(None)
def merge(a,b):
    if not a: return (((),tuple(range(b))),)
    if not b: return ((tuple(range(a)),()),)
    ret=[]
    for i,j in [(1,0),(0,1),(1,1)]:
        for p,q in merge(a-i,b-j):
            ret.append(((0,)*i+tuple(x+1 for x in p),(0,)*j+tuple(x+1 for x in q)))
    return tuple(ret)


def add(out,key,poly,neg=False,shift=0):
    q=out[key]
    if len(q)<len(poly)+shift:
        q.extend([0]*(len(poly)+shift-len(q)))
    for i,x in enumerate(poly): q[i+shift]+= -x if neg else x


def product(a,b):
    q=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): q[i+j]+=x*y
    return q


def vals(state):
    return {x for group in state for x in group[:4] if x>=0}


def remap(state,m):
    return tuple((*tuple(m[x] if x>=0 else -1 for x in row[:4]),row[4]) for row in state)


def norm(state):
    xs=sorted(vals(state)); ix={x:i for i,x in enumerate(xs)}
    return remap(state,ix),len(xs)


def ports(shape,side):
    for i,(lo,hi,a,b,one) in enumerate(shape):
        if one:
            yield side,i,a,3
        else:
            if a>=0: yield side,i,a,1
            if b>=0: yield side,i,b,2


def transition(a,b,maps,cross,parent_count):
    S=(a,b); pp=list(ports(a,0))+list(ports(b,1))
    ib=defaultdict(list)
    for i,u in enumerate(pp): ib[u[:2]].append(i)
    for (s,i),(t,j) in cross:
        lo,hi,*_=S[s][i]
        blo,bhi,*_=S[t][j]
        if hi>=0 and blo>=0 and hi>=blo: return
        if hi>=0 and any(hi>=pp[v][2] for v in ib[t,j]): return
        if blo>=0 and any(pp[u][2]>=blo for u in ib[s,i]): return
    forced=set()
    for (s,i),(t,j) in cross:
        for u in ib[s,i]:
            for v in ib[t,j]:
                if pp[u][2]>pp[v][2]: return
                if pp[u][2]==pp[v][2]: forced.add((u,v))
    # Strict comparison on every unselected edge forces exactly the tied cross port pairs.
    outseen={u for u,v in forced}; inseen={v for u,v in forced}
    if len(outseen)!=len(forced) or len(inseen)!=len(forced): return
    if any(not(pp[u][3]&2 and pp[v][3]&1) for u,v in forced): return
    ordinary=[[] for _ in range(parent_count)]
    for s,rows in enumerate(S):
        for i,(lo,hi,*_) in enumerate(rows):
            if lo>=0: ordinary[maps[s][i]].extend((lo,hi))
    open_ports=[[] for _ in range(parent_count)]
    for n,(s,i,r,flag) in enumerate(pp):
        lose=bool(n in inseen)+2*bool(n in outseen)
        f=flag&~lose; j=maps[s][i]
        if f: open_ports[j].append((r,f))
        else: ordinary[j].append(r)
    result=[]
    for rr,P in zip(ordinary,open_ports):
        ir=[r for r,f in P if f&1]; oor=[r for r,f in P if f&2]
        if len(ir)>1 or len(oor)>1: return
        result.append((min(rr,default=-1),max(rr,default=-1),next(iter(ir),-1),next(iter(oor),-1),any(f==3 for r,f in P)))
    yield tuple(result),len(forced)


def compute(tree,V,A):
    if isinstance(tree,int):
        return ((tree,),),{((0,0,-1,-1,False),):[1],((-1,-1,0,-1,False),):[1],
                           ((-1,-1,-1,0,False),):[1],((-1,-1,0,0,True),):[1]}
    left,X=compute(tree[0],V,A)
    right,Y=compute(tree[1],V,A)
    U=set(v for side in (left,right) for g in side for v in g)
    groups=defaultdict(list)
    for v in sorted(U):
        outside=tuple(((v,u) in A,(u,v) in A) for u in sorted(V-U))
        groups[outside].append(v)
    parent=tuple(tuple(g) for g in groups.values())
    owner={v:i for i,g in enumerate(parent) for v in g}
    maps=tuple(tuple(owner[g[0]] for g in side) for side in (left,right))
    cross=set()
    for s,l,t,r in [(0,left,1,right),(1,right,0,left)]:
        for i,x in enumerate(l):
            for j,y in enumerate(r):
                seen={(u,v) in A for u in x for v in y}
                assert len(seen)==1
                if True in seen: cross.add(((s,i),(t,j)))
    out=defaultdict(list)
    for a,P in X.items():
        aN=len(vals(a))
        for b,Q in Y.items():
            pq=product(P,Q)
            bN=len(vals(b))
            for x,y in merge(aN,bN):
                for z,ds in transition(remap(a,x),remap(b,y),maps,cross,len(parent)):
                    q,rem=norm(z)
                    sign=(len(set(x)|set(y))-rem+ds)%2
                    add(out,q,pq,sign,ds)
    return parent,{q:P for q,P in out.items() if any(P)}


def count(n,A,t):
    if n==0: return [1]
    cs,tab=compute(t,set(range(n)),A); out=[0]*(n+1)
    for state,p in tab.items():
        if any(a>=0 or b>=0 for a,b in [(g[2],g[3]) for g in state]): continue
        s=-1 if (n+len(vals(state)))%2 else 1
        for j,x in enumerate(p): out[j]+=s*x
    return out


def literal(n,A):
    edges=sorted(A); nums={e:1<<i for i,e in enumerate(edges)}
    S=set()
    def go(left,last,m):
        if not left:
            t=m
            while True:
                S.add(t)
                if t==0: break
                t=(t-1)&m
            return
        for v in left:
            if not any((u,v) in A for u in left):
                go(left-{v},v,m|nums.get((last,v),0))
    go(set(range(n)),None,0)
    out=[0]*(n+1)
    for t in S: out[t.bit_count()]+=1
    return out


def main(full=False):
    rng=Random(77319); cases=0
    for n in range(1,5):
        edges=list(combinations(range(n),2))
        for m in range(1<<len(edges)):
            A=H.hasse(n,[e for i,e in enumerate(edges) if (m>>i)&1])
            t=H.randomtree(list(range(n)),rng)
            assert count(n,A,t)==literal(n,A),(n,A,t)
            cases+=1
    for n,num in ([(5,10),(6,10),(7,3)] if full else [(5,10),(6,3)]):
        for i in range(num):
            A=H.hasse(n,[(u,v) for u,v in combinations(range(n),2) if rng.random()<0.24])
            t=H.randomtree(list(range(n)),rng)
            assert count(n,A,t)==literal(n,A),(n,A,t)
            cases+=1
    print(f'{cases} explicit clique-extrema DP histograms match literal linear extensions/subsets')


if __name__=='__main__':
    main('--full' in argv)
