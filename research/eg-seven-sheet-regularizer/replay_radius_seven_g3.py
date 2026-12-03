#!/usr/bin/env python3
"""Check literal higher supports and exhaust g3 radius seven references."""
from functools import lru_cache
from sys import argv
from replay_radius_six import test_bundle,load

def bits(x):
    while x:
        b=x&-x;x^=b
        yield b

def idx(b):return b.bit_length()-1

def demand(P,w):
    if any(t&w==t for t in P):return P
    return tuple(sorted([t for t in P if t&w!=w]+[w]))

@lru_cache(maxsize=32768)
def feasible(soft,anchor):
    if anchor>=0 and anchor.bit_count()<3:return False
    T=[]
    for p in soft:
        x=p&anchor
        if not x or any(not x&t for t in T):return False
        T.append(x)
    if anchor<0 or not T:return True
    V=list(bits(anchor))
    shared=anchor
    for t in T:shared&=t
    if shared or len(V)>5:return True
    def search(i,left,used,wants):
        if i==len(V):return left==0 and used>=3 and max(wants)==0
        rem=anchor&-V[i]
        if any(w and not t&rem for t,w in zip(T,wants)):return False
        for q in range(left+1):
            if search(i+1,left-q,used+bool(q),
                      tuple(max(0,w-(q if t&V[i] else 0)) for t,w in zip(T,wants))):
                return True
        return False
    return search(0,7,0,(4,)*len(T))

def main(poolfile,strictfile,softunary,softbinary,anchors,softlarge):
    w=[1,1,2,2,1,29];g=[1,1,3]
    pool=[tuple(map(int,l.split()))for l in open(poolfile)]
    assert len(pool)==len(set(pool))
    I={e:i for i,e in enumerate(pool)}
    inc=[0]*34
    for i,(u,v,_)in enumerate(pool):inc[u]|=1<<i;inc[v]|=1<<i
    bad=[inc[u]|inc[v]for u,v,_ in pool]
    weak=[0]*len(pool)
    U=0
    for l in open(softunary):
        e=tuple(map(int,l.split()))
        if e in I:U|=1<<I[e]
    for F,path in ((bad,strictfile),(weak,softbinary)):
        for l in open(path):
            z=tuple(map(int,l.split()))
            assert len(z)==7 and len({z[0],z[1],z[3],z[4]})==4 and z[-1] in (4,8,16,32)
            i,j=I.get(z[:3]),I.get(z[3:6])
            if i is not None and j is not None:F[i]|=1<<j;F[j]|=1<<i
    A=[[]for _ in pool];S=[[]for _ in pool]
    for kind,file,r in ((A,anchors,6),(S,softlarge,3)):
        n=0
        for row in load(file):
            K=test_bundle(row if kind is A else [row],w,g,r)
            if kind is A:assert len(K)>=3
            if not all(e in I for e in K):continue
            sup=sum(1<<I[e]for e in K)
            for b in bits(sup):kind[idx(b)].append(sup)
            n+=1
        print('independently validated higher',r,n,flush=True)
    calls=0
    def go(live,chosen,todo,soft,anchor):
        nonlocal calls
        calls+=1
        if not todo:return True
        slot=min(bits(todo),key=lambda p:(inc[idx(p)]&live).bit_count())
        for b in bits(inc[idx(slot)]&live):
            j=idx(b); prefix=chosen|b
            new=live&~bad[j];h=anchor
            for q in A[j]:
                miss=q&~prefix
                if not miss:h&=q
            if h>=0 and h.bit_count()<3:continue
            for q in A[j]:
                miss=q&~prefix
                if miss.bit_count()==1 and (q&h).bit_count()<3:new&=~miss
            weaknow=soft
            if b&U:weaknow=demand(weaknow,b)
            for p in bits(chosen&weak[j]):weaknow=demand(weaknow,p|b)
            for q in S[j]:
                if q&prefix==q:weaknow=demand(weaknow,q)
            if not feasible(weaknow,h):continue
            u,v,_=pool[j]
            if go(new,prefix,todo&~((1<<u)|(1<<v)),weaknow,h):return True
        return False
    assert not go((1<<len(pool))-1,0,(1<<34)-16,(),-1)
    print('independent uncached g3 radius-seven center exclusion',calls,flush=True)
if __name__=='__main__':main(*argv[1:])
