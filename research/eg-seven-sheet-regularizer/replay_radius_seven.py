#!/usr/bin/env python3
"""Independent exact radius-seven g5 quotient reference exhaustion.

Separately verify the literal primitive strict/soft binary clauses and
the radius-seven two-phase binary clauses before calling this replay.
"""
from pathlib import Path
from functools import lru_cache
from itertools import combinations
import sys
import audit_radius_seven as au
from replay_radius_six import test_bundle,load

w=[1,1,2,2,1,29];g=[1,1,5]
def mask(seq,idx):
    return sum(1<<idx[x]for x in seq)
def B(x):
    while x:
        t=x&-x;x^=t
        yield t
def index(t):return t.bit_length()-1
def normalized(P,w):
    if any(t&w==t for t in P):return P
    return tuple(sorted([t for t in P if t&w!=w]+[w]))
@lru_cache(maxsize=16384)
def possible(P,A):
    if A==0:return False
    if not P:return True
    # -1 denotes no selected strict family; disjoint soft demands
    # already consume more than seven removals.
    T=[]
    for x in P:
        x&=A
        if not x or any(not x&u for u in T):return False
        T.append(x)
    if A<0:return True
    n=A.bit_count()
    if n<2:return False
    I=A
    for z in T:I&=z
    if I or n>5:return True
    V=list(B(A))
    T=[[int(bool(v&t)) for v in V]for t in T]
    want=[[0]*len(V)for _ in T]
    def visit(d,b,r):
        if d==n:return b==0 and r>=2 and all(sum(x*y for x,y in zip(seq,count))>=4 for seq in T)
        for take in range(b+1):
            count[d]=take
            if visit(d+1,b-take,r+(take>0)):return True
        count[d]=0
        return False
    count=[0]*n
    return visit(0,7,0)
def main(P,strb,softu,softb,Aseq,Sseq,phase,Nseq):
    pool=[tuple(map(int,l.split()))for l in open(P)]
    I={e:i for i,e in enumerate(pool)}
    inc=[0]*34
    for i,(u,v,_)in enumerate(pool):inc[u]|=1<<i;inc[v]|=1<<i
    bad=[inc[u]|inc[v]for u,v,_ in pool]
    stry=[0]*len(pool);sft=[0]*len(pool)
    print('primitive soft unary',flush=True)
    sun=0
    for l in open(softu):
        e=tuple(map(int,l.split()))
        if e in I:sun|=1<<I[e]
    for F,path,K in ((stry,strb,7),(sft,softb,7),(bad,phase,10)):
        for l in open(path):
            z=tuple(map(int,l.split())); assert len(z)==K
            u,v=I.get(z[:3]),I.get(z[3:6])
            if u is not None and v is not None:
                F[u]|=1<<v;F[v]|=1<<u
    print('primitive tables assembled',flush=True)
    A=[[]for i in pool];S=[[]for i in pool];N=[[]for i in pool]
    m=(1<<len(pool))-1
    for q,path in [('A',Aseq),('S',Sseq),('N',Nseq)]:
        count=0
        for z in load(path):
            if q=='A':C=test_bundle(z,w,g,6)
            elif q=='S':C=test_bundle([z],w,g,3)
            else:
                au.check(z)
                _,bundle=z;C=tuple(sorted({tuple(o)for z in bundle for o in z[1]}))
            if not all(i in I for i in C):continue
            p=mask(C,I); K=A if q=='A'else S if q=='S'else N
            if p.bit_count()==1 and q=='N':m&=~p
            elif p.bit_count()==1 and q=='A':m&=~p
            elif p.bit_count()==2 and q in ('A','N'):
                x,y=list(B(p));F=stry if q=='A'else bad
                F[index(x)]|=y;F[index(y)]|=x
            else:
                for x in B(p):K[index(x)].append(p)
            count+=1
        print('verified',q,count,'higher clauses',flush=True)
    calls=0
    def rec(a,chosen,unseen,soft,anchor):
        nonlocal calls
        calls+=1
        if not unseen:return True
        slot=min(B(unseen),key=lambda p:(a&inc[index(p)]).bit_count())
        for t in B(a&inc[index(slot)]):
            i=index(t); p=chosen|t; z=a&~bad[i]
            ok=True
            for q in N[i]:
                r=q&~p
                if not r:ok=False;break
                if r&z==r and r.bit_count()==1:z&=~r
            if not ok:continue
            h=anchor
            for u in B(stry[i]&chosen):
                h&=u|t
                if h.bit_count()<2:break
            if h>=0 and h.bit_count()<2:continue
            for q in A[i]:
                if q&p==q:h&=q
            if h>=0 and h.bit_count()<2:continue
            if h>=0:
                if anchor<0:
                    for u in B(chosen):z&=~stry[index(u)]
                z&=~stry[i]
                for q in A[i]:
                    r=q&~p
                    if r&z==r and r.bit_count()==1 and (q&h).bit_count()<2:z&=~r
            P=soft
            if t&sun:P=normalized(P,t)
            for u in B(sft[i]&chosen):P=normalized(P,u|t)
            if not possible(P,h):continue
            for q in S[i]:
                if q&p==q:P=normalized(P,q)
            if not possible(P,h):continue
            u,v,_=pool[i]
            if rec(z,p,unseen&~((1<<u)|(1<<v)),P,h):return True
        return False
    assert not rec(m,0,(1<<34)-16,(),-1)
    print('independent uncached radius-seven matching exhaustion',calls,flush=True)
if __name__=='__main__':main(*sys.argv[1:])
