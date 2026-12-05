#!/usr/bin/env python3
"""Working exact replay for a fixed number of marked module occurrences."""
import importlib.util
from fractions import Fraction
from functools import lru_cache
from math import factorial
from pathlib import Path
from random import Random

q = Path(__file__).with_name("modular-quotient-markers.py")
spec = importlib.util.spec_from_file_location("marks", q)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
co = lambda D,N: m.counter.reference(D,N,[1]*len(D))


def relabel_closure(rows):
    n = len(rows)
    order = []
    waiting = set(range(n))
    done = 0
    while waiting:
        v = min(x for x in waiting if not rows[x] & ~done)
        waiting.remove(v)
        order.append(v)
        done |= 1 << v
    where = {v:i for i,v in enumerate(order)}
    edges = [(where[u],where[v]) for v,row in enumerate(rows) for u in range(n) if row>>u&1]
    return m.counter.closed(n,edges), where, order


def split(P, sizes, ranks, query=None):
    n = len(P)
    origin = []
    amounts = []
    mark = {}
    child_type = [[] for _ in range(n)]
    for i,size in enumerate(sizes):
        pieces = [size] if i not in ranks else [ranks[i],1,size-1-ranks[i]]
        for j,s in enumerate(pieces):
            if not s:
                continue
            v = len(origin)
            if i in ranks and j==1:
                mark[i] = v
            origin.append(i)
            amounts.append(s)
            child_type[i].append(v)
    rel = [0]*len(origin)
    for u,v in m.counter.hasse(P):
        for a in child_type[u]:
            for b in child_type[v]:
                rel[b] |= 1<<a
    for labels in child_type:
        for u,v in zip(labels,labels[1:]):
            rel[v] |= 1<<u
    if query is not None:
        x,y = query
        rel[mark[y]] |= 1<<mark[x]
    Q,where,order = relabel_closure(rel)
    C = m.exact_cover(P)
    D = {where[q] for q,c in enumerate(origin) if c in C or c in ranks}
    mark = {i:where[v] for i,v in mark.items()}
    assert len(D) <= len(C)+3*len(ranks)
    assert all(u in D or v in D for u,v in m.counter.hasse(Q))
    return Q,[amounts[q] for q in order],D,mark


def interp(points):
    n = len(points)
    ans = [Fraction(0)]*n
    diff = points[:]
    falling = [1]
    for j in range(n):
        for i,c in enumerate(falling):
            ans[i] += Fraction(diff[0]*c,factorial(j))
        diff = [b-a for a,b in zip(diff,diff[1:])]
        nxt = [0]*(len(falling)+1)
        for i,c in enumerate(falling):
            nxt[i] -= j*c
            nxt[i+1] += c
        falling = nxt
    return ans


def absolute_ranks(P, sizes, i, r, coefficient=co):
    Q,N,D,mark = split(P,sizes,{i:r})
    ys = [m.by_markers(Q,N,D,coefficient,mark[i],t) for t in range(sum(N))]
    vals = interp(ys)
    assert all(c.denominator == 1 and c>=0 for c in vals)
    return tuple(int(c) for c in vals)


def pair_count(P, sizes, i, r, j, s):
    if P[j]>>i&1:
        return m.direct_word_count(P,sizes)
    if P[i]>>j&1:
        return 0
    Q,N,D,_ = split(P,sizes,{i:r,j:s},(i,j))
    return m.by_markers(Q,N,D,co)


def labels(T):
    if isinstance(T,int):
        return (T,)
    return tuple(x for child in T[1] for x in labels(child))


@lru_cache(None)
def ranks_tree(T,x):
    if isinstance(T,int):
        return (1,)
    P,K = T
    L = [labels(t) for t in K]
    sizes = tuple(map(len,L))
    i = next(i for i,l in enumerate(L) if x in l)
    local = ranks_tree(K[i],x)
    out = [0]*sum(sizes)
    mult = 1
    for j,t in enumerate(K):
        if j!=i:
            mult *= m.from_tree(t,co)[1]
    for r,n in enumerate(local):
        if n:
            for k,ways in enumerate(absolute_ranks(P,sizes,i,r)):
                out[k] += mult*n*ways
    return tuple(out)


def pair_tree(T,x,y):
    P,K = T
    L = [labels(t) for t in K]
    sizes = tuple(map(len,L))
    i,j = [next(i for i,l in enumerate(L) if a in l) for a in [x,y]]
    mult = 1
    for k,t in enumerate(K):
        if k not in (i,j):
            mult *= m.from_tree(t,co)[1]
    if i==j:
        return pair_tree(K[i],x,y)*mult*m.direct_word_count(P,sizes)
    return mult*sum(a*b*pair_count(P,sizes,i,r,j,s)
                    for r,a in enumerate(ranks_tree(K[i],x)) if a
                    for s,b in enumerate(ranks_tree(K[j],y)) if b)


def literal_stats(P):
    n = len(P)
    ranks = [[0]*n for _ in P]
    pairs = [[0]*n for _ in P]
    def recurse(word, done):
        if len(word)==n:
            for i,x in enumerate(word):
                ranks[x][i]+=1
                for y in word[i+1:]:
                    pairs[x][y]+=1
        else:
            for i,row in enumerate(P):
                if not (done>>i&1) and not row&~done:
                    recurse(word+[i],done|(1<<i))
    recurse([],0)
    return ranks,pairs


def run():
    rng = Random(15629)
    label=0
    def tree(depth):
        nonlocal label
        if not depth or rng.randrange(5)==0:
            x=label
            label+=1
            return x
        n=2+rng.randrange(2)
        P=tuple(m.counter.closed(n,[(u,v) for v in range(n) for u in range(v) if rng.randrange(2)]))
        return P,tuple(tree(depth-1) for _ in P)
    ranks_n=pairs_n=nv=prime=0
    for fixture in range(65):
        label=0
        if fixture<10:
            weights=[1+rng.randrange(2) for _ in range(4)]
            modules=[]
            for j,w in enumerate(weights):
                if w==1:
                    modules.append(label)
                else:
                    modules.append(((0,int(rng.randrange(2))), (label,label+1)))
                label+=w
            T=((0,0,3,2),tuple(modules))
            prime+=1
        else:
            T=tree(2+rng.randrange(2))
        if not 2<=label<=9:
            continue
        P=m.literal_tree(T)
        r,p=literal_stats(P)
        for x in range(label):
            rr=ranks_tree(T,x)
            assert rr==tuple(r[x]),(T,x,rr,r[x])
            ranks_n+=1
            for y in range(label):
                if y!=x:
                    a=pair_tree(T,x,y)
                    assert a==p[x][y],(T,x,y,a,p[x][y])
                    pairs_n+=1
        nv+=1
    print(f"{nv} modular trees ({prime} prime quotient fixtures); {ranks_n} literal rank profiles; {pairs_n} literal ordered-pair counts")


if __name__=="__main__":
    run()
