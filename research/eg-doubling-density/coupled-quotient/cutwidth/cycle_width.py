#!/usr/bin/env python3
"""Exact cycle-length menus from a supplied vertex order, no external libs."""
from random import Random

def cycle_lengths(n, edges, order=None):
    if order is None:order=list(range(n))
    assert sorted(order)==list(range(n))
    position={v:i for i,v in enumerate(order)}
    ending=[[] for _ in range(n)]
    forget=[[] for _ in range(n)]
    last=list(range(n))
    E=[]
    for u,v in edges:
        a,b=sorted((position[u],position[v]))
        assert a!=b
        E.append((a,b))
        ending[b].append(a)
        last[a]=max(last[a],b)
    assert len(set(E))==len(E)
    for a,b in enumerate(last):forget[b].append(a)
    table={((),frozenset()):1}
    out=0;peak=1
    for v in range(n):
        for u in ending[v]:
            after=dict(table)
            for (P,S),bits in table.items():
                if u in S or v in S:continue
                partners={}
                for a,b in P:partners[a]=b;partners[b]=a
                pu,pv=partners.get(u),partners.get(v)
                if pu==v:
                    if len(P)==1:out|=bits<<1
                    continue
                new=tuple(e for e in P if u not in e and v not in e)
                ab=tuple(sorted((pu if pu is not None else u,pv if pv is not None else v)))
                sat=S | frozenset(w for w in (u,v) if w in partners)
                key=(tuple(sorted(new+(ab,))),sat)
                after[key]=after.get(key,0)|(bits<<1)
            table=after
            peak=max(peak,len(table))
        if forget[v]:
            F=frozenset(forget[v]);after={}
            for (P,S),bits in table.items():
                if any(a in F or b in F for a,b in P):continue
                key=P,S-F
                after[key]=after.get(key,0)|bits
            table=after
    return out,peak

def brute(n,edges):
    A=[[] for _ in range(n)]
    for a,b in edges:A[a].append(b);A[b].append(a)
    out=0
    def visit(root,v,used,size):
        nonlocal out
        for w in A[v]:
            if w==root and size>=3:out|=1<<size
            if w>root and not (used>>w)&1:visit(root,w,used|1<<w,size+1)
    for j in range(n):visit(j,j,1<<j,1)
    return out

def run():
    rng=Random(997714)
    ncheck=0
    for n in range(1,12):
        for _ in range(100):
            chance=rng.random()*0.52
            E=[(a,b) for a in range(n) for b in range(a+1,n) if rng.random()<chance]
            P=list(range(n));rng.shuffle(P)
            assert cycle_lengths(n,E,P)[0]==brute(n,E)
            ncheck+=1
    print(ncheck,'independent literal simple-cycle comparisons')
    for k in (2,7,33,250,2048):
        E=[(2*j,2*j+1) for j in range(k)]+[(2*j+i,2*(j+1)+i) for j in range(k-1) for i in (0,1)]
        bits,peak=cycle_lengths(2*k,E)
        assert bits==sum(1<<z for z in range(4,2*k+1,2))
        print('ladder',2*k,'vertices; peak',peak,'states')
if __name__=='__main__':run()
