#!/usr/bin/env python3
"""Literal hypercube controls for affine odd-square extension theorems."""
from collections import defaultdict
from itertools import combinations
from random import Random

def data(n):
    edges=[(x,i) for i in range(n) for x in range(1<<n) if not x>>i&1]
    sq=[((x,i),(x,j),(x^(1<<j),i),(x^(1<<i),j))
        for i,j in combinations(range(n),2) for x in range(1<<n) if not (x>>i&1 or x>>j&1)]
    per=defaultdict(list)
    for z in sq:
        for e in z:per[e].append(z)
    return edges,sq,per

def fr(rows,b,x,i):
    return ((rows[i]&x).bit_count()^ (b>>i))&1

def seed(edges,rows,b):
    return {e for e in edges if fr(rows,b,*e)}

def gf2rank(vals):
    r={}
    for a in vals:
        while a and a.bit_length() in r:a^=r[a.bit_length()]
        if a:r[a.bit_length()]=a
    return len(r)

def blockers(S,es,per,rows,b):
    g={}
    for e in es:
        x,i=e
        if e in S:continue
        k=sum(all(f in S for f in z if f!=e) for z in per[e])
        assert k==sum(fr(rows,b,x,j) for j in range(len(rows)) if rows[i]>>j&1)
        g[e]=k
    return g

def energy_check(rows,b,es,sq,per,rng):
    n=len(rows);m=1<<(n-1)
    E=seed(es,rows,b)
    assert len(E)*2<=(n+1)*m
    assert all(sum(e in E for e in z)%2 for z in sq)
    kk=blockers(E,es,per,rows,b)
    for i,h in enumerate(rows):
        jset=[j for j in range(n) if h>>j&1]
        d=len(jset)
        assert 2*gf2rank(rows[j]&h for j in jset)>=d-1
        nb=sum(k*16<=d for (x,j),k in kk.items() if i==j)
        assert nb**8*(1<<d)<=(2*m)**8
    R={e for e in E if rng.randrange(17)==0}
    G=E-R
    pool=list(set(es)-E);rng.shuffle(pool)
    for e in pool:
        if all(not all(f in G for f in z if f!=e) for z in per[e]):
            G.add(e)
    assert not any(all(e in G for e in z) for z in sq)
    assert sum(rows[i].bit_count() for (x,i) in G-E
               if 16*kk[x,i]>rows[i].bit_count())<=16*len(R)*(n-1)
    num=2*(len(G)+len(R))-(n+134)*m
    assert num<=0 or num*num<=128*len(R)*n*m
    return len(G-E)

def tournament(n,bits):
    rows=[0]*n
    for k,(i,j) in enumerate(combinations(range(n),2)):
        if bits>>k&1: rows[i]|=1<<j
        else: rows[j]|=1<<i
    return rows

def transitive(n):
    return [(1<<n)-(1<<(i+1)) for i in range(n)]

def v_edge(v):
    i=v.bit_length()-1
    return (v^(1<<i),i)

def build(n):
    if n==0:return set()
    if n==1:return {1}
    A=build(n-2)
    V=[x for x in range(1<<(n-2)) if x.bit_count()%2==0]
    B=set(V)
    middle=A|{(1<<(n-2))+x for x in B}
    return middle|{(1<<(n-1))+x for x in range(1<<(n-1)) if x not in B}

def small_transitive(n):
    es,sq,per=data(n)
    E=seed(es,transitive(n),0)
    cand=sorted(e for e,k in blockers(E,es,per,transitive(n),0).items() if not k)
    assert set(cand)=={v_edge(x) for x in range(1,1<<n)}
    ed={e:i for i,e in enumerate(cand)}
    prohibited=set()
    for z in sq:
        if all(e in E or e in ed for e in z):
            absent=[e for e in z if e not in E]
            prohibited.add(sum(1<<ed[e] for e in absent))
    assert all(p.bit_count()==3 for p in prohibited)
    mx=max(s.bit_count() for s in range(1<<len(cand))
           if not any(s&p==p for p in prohibited))
    assert mx==(1<<(n+1))//3
    return mx

if __name__=='__main__':
    assert 17**8<2*16**8 and 32**16<2*31**16
    rng=Random(8106); cases=tot=0
    for n in (2,3,4,5,6,7,8):
        es,sq,per=data(n)
        seeds=range(1<<(n*(n-1)//2)) if n<=4 else [rng.getrandbits(n*(n-1)//2) for _ in range(50)]
        for bits in seeds:
            rows=tournament(n,bits)
            bs=range(1<<n) if n<=4 else range(3)
            for b in bs:
                tot+=energy_check(rows,b if n<=4 else rng.randrange(1<<n),es,sq,per,rng)
                cases+=1
    print('literal affine seed/edit controls:',cases,'added edges checked:',tot)
    print('exhaustive transitive added maxima through dimension four:',
          [small_transitive(n) for n in range(1,5)])
    for n in range(1,13):
        es,sq,_=data(n)
        E=seed(es,transitive(n),0)
        A={v_edge(v) for v in build(n)}
        assert not E&A and len(A)==(1<<(n+1))//3
        G=E|A
        assert not any(all(e in G for e in z) for z in sq)
    print('transitive attainment checked with literal squares through dimension 12')
