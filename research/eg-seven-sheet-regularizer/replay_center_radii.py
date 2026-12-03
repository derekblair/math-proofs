#!/usr/bin/env python3
"""Validate literal strict witnesses and independently exhaust at radius 8."""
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
    return tuple((z,*rest) for z in range(b+1) for rest in distributions(n-1,b-z))

@lru_cache(None)
def allowance(n,total,need_touch,mask,threshold):
    if threshold<0:threshold=0
    return sum(1<<i for i,count in enumerate(distributions(n,total))
               if sum(bool(x) for x in count)>=need_touch
               and sum(x for j,x in enumerate(count) if mask>>j&1)>=threshold)

@lru_cache(maxsize=32768)
def feasible(soft,strict,budget,min_touch):
    if not strict:
        return not any(not (a&b or a&c or b&c) for i,a in enumerate(soft)
                       for j,b in enumerate(soft[:i]) for c in soft[:j])
    anchor=min(strict,key=int.bit_count)
    n=anchor.bit_count(); out=budget-7
    if n+out<min_touch:return False
    if n>5:return True
    V=list(bits(anchor))
    demands=tuple((q,7) for q in strict)+tuple((q,4) for q in soft)
    R=[]
    for q,want in demands:
        mask=sum(1<<i for i,v in enumerate(V) if v&q)
        R.append((q&~anchor,want,mask))
    options=0
    for j,_,_ in R:options|=j
    # Include phantom labels not present in a current demand.
    phantom=1<<((options|anchor).bit_length()+1)
    values=tuple(bits(options))+(phantom,phantom<<1)
    for outside in range(out+1):
        for seq in combinations_with_replacement(values,outside):
            used=len(set(seq))
            if n+used<min_touch:continue
            ok=-1
            for ext,want,mask in R:
                z=want-sum(bool(ext&b) for b in seq)
                ok&=allowance(n,budget-outside,min_touch-used,mask,z)
                if not ok:break
            if ok:return True
    return False

def main(budget,min_touch,g0,poolfile,strictfile,softunary,softbinary,phases,anchors):
    w=[1,1,2,2,1,29];g=[1,1,int(g0)]
    budget,min_touch=int(budget),int(min_touch);assert (budget,min_touch) in {(8,3),(8,4),(9,4)}
    pool=[tuple(map(int,l.split()))for l in open(poolfile)]
    assert len(pool)==len(set(pool))
    I={e:i for i,e in enumerate(pool)}
    inc=[0]*34
    for i,(u,v,_)in enumerate(pool):inc[u]|=1<<i;inc[v]|=1<<i
    bad=[inc[u]|inc[v]for u,v,_ in pool]
    weak=[0]*len(pool);strong=[0]*len(pool)
    U=0
    for l in open(softunary):
        e=tuple(map(int,l.split()))
        if e in I:U|=1<<I[e]
    for F,path,n in ((bad if (budget,min_touch)==(8,4) else strong,strictfile,7),(weak,softbinary,7),(bad,phases,10)):
        for l in open(path):
            z=tuple(map(int,l.split()))
            assert len(z)==n and len({z[0],z[1],z[3],z[4]})==4
            i,j=I.get(z[:3]),I.get(z[3:6])
            if i is not None and j is not None:F[i]|=1<<j;F[j]|=1<<i
    A=[0]*len(pool)
    listed=[]
    arity=[0]*16
    for row in load(anchors):
        K=test_bundle(row,w,g,6)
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
    def go(live,chosen,todo,soft,strict,hits):
        nonlocal calls
        calls+=1
        if not todo:return True
        slot=min(bits(todo),key=lambda p:(inc[idx(p)]&live).bit_count())
        for b in bits(inc[idx(slot)]&live):
            j=idx(b); prefix=chosen|b
            new=live&~bad[j]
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
            if b&U:P=demand(P,b)
            for s in bits(chosen&weak[j]):P=demand(P,s|b)
            if not feasible(P,Q,budget,min_touch):continue
            u,v,_=pool[j]
            if go(new,prefix,todo&~((1<<u)|(1<<v)),P,Q,acc):return True
        return False
    assert not go((1<<len(pool))-1,0,(1<<34)-16,(),(),(0,0,0,0))
    print('independent uncached center exclusion',budget,g0,calls,flush=True)
if __name__=='__main__':main(*argv[1:])
