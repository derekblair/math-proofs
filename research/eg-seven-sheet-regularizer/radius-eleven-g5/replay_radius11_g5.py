#!/usr/bin/env python3
"""Validate literal strict witnesses and independently exhaust at radius eleven."""
from functools import lru_cache
from sys import argv
from itertools import combinations_with_replacement
from replay_radius_six import test_bundle,load

def bits(x):
    assert x>=0
    while x:
        b=x&-x;x^=b
        yield b
def idx(b):return b.bit_length()-1
def demand(P,w):
    if any(t&w==t for t in P):return P
    return tuple(sorted([t for t in P if t&w!=w]+[w]))

@lru_cache(maxsize=32768)
def distributions(n,b):
    if n==0:return ((),) if b==0 else ()
    return tuple((z,*rest) for z in range(min(6,b)+1) for rest in distributions(n-1,b-z))

@lru_cache(None)
def allowance(n,total,need_touch,mask,threshold,outer_max):
    if threshold<0:threshold=0
    return sum(1<<i for i,count in enumerate(distributions(n,total))
               if sum(bool(x) for x in count)>=need_touch
               and sum(sorted(count,reverse=True)[:2])<=7
               and max(count)+max(1,outer_max)<=7
               and sum(x for j,x in enumerate(count) if mask>>j&1)>=threshold)

@lru_cache(maxsize=32768)
def feasible(soft,strict,phase):
    if not strict and not phase:
        return not any(not (a&b or a&c or b&c) for i,a in enumerate(soft)
                       for j,b in enumerate(soft[:i]) for c in soft[:j])
    anchor=phase[0] if phase else min(strict,key=int.bit_count)
    n=anchor.bit_count(); out=4
    if n>4:return True
    V=list(bits(anchor))
    demands=tuple((q,8) for q in phase)+tuple((q,7) for q in strict)+tuple((q,4) for q in soft)
    R=[]
    for q,want in demands:
        mask=sum(1<<i for i,v in enumerate(V) if v&q)
        R.append((q&~anchor,want,mask))
    options=0
    for j,_,_ in R:options|=j
    phantom=1<<(max(anchor,options).bit_length()+1)
    values=tuple(bits(options))+(phantom,phantom<<1,phantom<<2,phantom<<3)
    for outside in range(out+1):
        for seq in combinations_with_replacement(values,outside):
            used=len(set(seq))
            outer_max=max((seq.count(k) for k in seq),default=0)
            if n+used<4:continue
            if sum(sorted((seq.count(k) for k in set(seq)),reverse=True)[:2])>7:continue
            ok=-1
            for ext,want,mask in R:
                z=want-sum(bool(ext&b) for b in seq)
                ok&=allowance(n,11-outside,4-used,mask,z,outer_max)
                if not ok:break
            if ok:return True
    return False

def main(g0,poolfile,strictfile,softunary,softbinary,phases,anchors,cap):
    w=[1,1,2,2,1,29];g=[1,1,int(g0)]
    assert int(g0) in (3,5)
    pool=[tuple(map(int,l.split()))for l in open(poolfile)]
    assert len(pool)==len(set(pool))
    I={e:i for i,e in enumerate(pool)}
    inc=[0]*34
    for i,(u,v,_)in enumerate(pool):inc[u]|=1<<i;inc[v]|=1<<i
    bad=[inc[u]|inc[v]for u,v,_ in pool]
    weak=[0]*len(pool);strong=[0]*len(pool);raised=[0]*len(pool)
    U=0
    for l in open(softunary):
        e=tuple(map(int,l.split()))
        if e in I:U|=1<<I[e]
    for F,path,n in ((strong,strictfile,7),(weak,softbinary,7),(bad,phases,10)):
        for l in open(path):
            z=tuple(map(int,l.split()))
            assert len(z)==n and len({z[0],z[1],z[3],z[4]})==4
            i,j=I.get(z[:3]),I.get(z[3:6])
            if i is not None and j is not None:F[i]|=1<<j;F[j]|=1<<i
    A=[0]*len(pool)
    H=[[] for _ in pool]
    for l in open(cap):
        z=tuple(map(int,l.split())); assert len(z)==10 and z[0]==3
        T=[I.get(z[i:i+3]) for i in (1,4,7)]
        if None not in T:
            for i in T:
                H[i].append(sum(1<<j for j in T if i!=j))
    listed=[]
    arity=[0]*16
    for l in open(anchors):
        z=tuple(map(int,l.split())); assert len(z)==1+3*z[0]
        K=[z[i:i+3] for i in range(1,len(z),3)]
        assert 3<=len(K)<=15
        if not all(e in I for e in K):continue
        sup=sum(1<<I[e]for e in K)
        b=1<<len(listed)
        listed.append(sup)
        arity[len(K)]|=b
        for o in K:A[I[o]]|=b
    print('independently validated higher strict families',len(listed),flush=True)
    arities=[(k,a) for k,a in enumerate(arity) if a]
    calls=0
    def go(live,chosen,todo,soft,strict,phase,hits):
        nonlocal calls
        calls+=1
        if calls%50000==0:print("progress",calls,flush=True)
        if not todo:return True
        slot=min(bits(todo),key=lambda p:(inc[idx(p)]&live).bit_count())
        for b in bits(inc[idx(slot)]&live):
            j=idx(b); prefix=chosen|b
            new=live&~bad[j]
            reject=False
            for T in H[j]:
                m=T&~prefix
                if not m:
                    reject=True
                    break
                if not (m&(m-1)):
                    new&=~m
            if reject:continue
            F=phase
            for s in bits(chosen&raised[j]):F=demand(F,s|b)
            Q=strict
            for s in bits(chosen&strong[j]):Q=demand(Q,s|b)
            carry=A[j]
            acc=[]
            for v in hits:
                acc.append(v^carry)
                carry&=v
            assert not carry
            active=0
            for n,l in arities:
                z=l&A[j]
                for k,v in enumerate(acc):
                    z&=v if n>>k&1 else ~v
                active|=z
            for q in bits(active):
                Q=demand(Q,listed[idx(q)])
            P=soft
            if b&U:
                if chosen&U:continue
                new&=~U
                P=demand(P,b)
            for s in bits(chosen&weak[j]):P=demand(P,s|b)
            if not feasible(P,Q,F):continue
            u,v,_=pool[j]
            if go(new,prefix,todo&~((1<<u)|(1<<v)),P,Q,F,acc):return True
        return False
    assert not go((1<<len(pool))-1,0,(1<<34)-16,(),(),(),(0,0,0,0))
    print('independent radius11 center exclusion using complementary robust13',g0,calls,flush=True)
if __name__=='__main__':main(*argv[1:])
