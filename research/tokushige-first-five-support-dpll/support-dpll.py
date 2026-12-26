#!/usr/bin/env python3
"""Stdlib exact support cover using eight six-block orbits and 63 lines."""
from itertools import permutations, product, combinations


def as_type(n):
    return (0,n%3,n//3%3,n//9)


def as_int(t):
    return t[1]+3*t[2]+9*t[3]


def vertices(mask):
    return tuple(i for i in range(27) if mask>>i&1)


def is_balanced(labels, word):
    return len(word)==len(labels) and len(word)%3==0 and all(
        sum((a-z[i])%3==d for z,a in zip(labels,word))==len(word)//3
        for i in range(4) for d in range(3))


SEEDS=[(245,[0,1,0,2,1,2]),(5658,[0,1,2,2,1,0]),(6048,[0,1,2,1,0,2]),
       (6723,[0,2,1,0,1,2]),(7504,[0,1,2,1,0,2]),(7560,[0,2,1,1,0,2]),
       (263333,[0,2,1,0,2,1]),(2703617,[0,1,0,2,1,2])]


def sextuples():
    roster={}
    orbit_sizes=[]
    for mask,word in SEEDS:
        labels=list(map(as_type,vertices(mask)))
        assert is_balanced(labels,word)
        start=len(roster)
        for pi,sign,dt in product(permutations(range(4)),(1,2),product(range(3),repeat=3)):
            delta=(0,)+dt
            newlabels=[tuple((sign*(z[pi[i]]-z[pi[0]])+delta[i])%3 for i in range(4))
                       for z in labels]
            newword=[(sign*(w-z[pi[0]]))%3 for z,w in zip(labels,word)]
            assert is_balanced(newlabels,newword)
            ordered=sorted(zip(map(as_int,newlabels),newword))
            vertices_=tuple(x for x,_ in ordered)
            assert len(set(vertices_))==6
            outmask=sum(1<<x for x in vertices_)
            roster[outmask]=tuple(w for _,w in ordered)
        orbit_sizes.append(len(roster)-start)
    assert orbit_sizes==[54,108,324,648,648,648,648,27]
    assert len(roster)==3105
    return roster


def triples():
    roster={}
    for labels,d in product(product(range(3),repeat=3),product(range(2),repeat=3)):
        if d==(0,0,0):
            continue
        z=[(0,)+tuple((a+i*b)%3 for a,b in zip(labels,d)) for i in range(3)]
        w=[(-i)%3 for i in range(3)]
        assert is_balanced(z,w)
        rows=sorted(zip(map(as_int,z),w))
        mask=sum(1<<x for x,_ in rows)
        roster[mask]=tuple(w for _,w in rows)
    assert len(roster)==63
    return roster


def coverage():
    lines,sixes=triples(),sextuples()
    by_max=[[e for e in lines if e.bit_length()-1==i] for i in range(27)]
    count=0
    witnesses=set()
    def search(picked,mask,start):
        nonlocal count
        if len(picked)==10:
            count+=1
            edge=next((sum(1<<i for i in e) for e in combinations(picked,6)
                       if sum(1<<i for i in e) in sixes),None)
            assert edge is not None,picked
            witnesses.add(edge)
            return
        for i in range(start,28-(10-len(picked))):
            nextmask=mask|(1<<i)
            if not any(nextmask&e==e for e in by_max[i]):
                search(picked+(i,),nextmask,i+1)
    search((0,),1,1)
    assert count==100270
    return count,len(witnesses)



# Keep the emitter and checker independent. Neither should be trusted by the
# planned Lean reflection; each certified branch carries just masks/edge IDs.
from collections import Counter
import base64
import hashlib
import sys

WEIGHTS=(0,0,3600,900,400,225,144)
UNIV=(1<<27)-1


def roster():
    return sorted((triples()|sextuples()).keys())


def emit(edges):
    tokens=[]
    def walk(avail,live,k):
        if avail.bit_count()<k:
            tokens.extend((0,0))
            return
        assert k>0
        forced=0
        force_ids=[]
        for i in live:
            r=edges[i]&avail
            assert r!=0
            if r.bit_count()==1 and not (r&forced):
                force_ids.append(i)
                forced|=r
        tokens.extend([len(force_ids),*force_ids])
        if forced:
            avail&=~forced
            live=[i for i in live if not edges[i]&forced]
            if avail.bit_count()<k:
                tokens.append(0)
                return
        need=avail.bit_count()-k+1
        hits=[0]*27
        buckets=[[] for _ in range(7)]
        for i in live:
            residual=edges[i]&avail
            c=residual.bit_count()
            assert 2<=c<=6,(avail,k,i,c)
            for t in vertices(residual):
                hits[t]+=WEIGHTS[c]
            buckets[c].append((residual,i))
        packed=[]
        used=0
        for bucket in buckets:
            for r,i in bucket:
                if not r&used:
                    used|=r
                    packed.append(i)
                    if len(packed)==need:
                        tokens.extend([1,len(packed),*packed])
                        return
        branch=max(vertices(avail),key=lambda i:(hits[i],-i))
        p=1<<branch
        tokens.extend((2,branch))
        walk(avail&~p,live,k-1)
        walk(avail&~p,[i for i in live if not edges[i]&p],k)
    walk(UNIV^1,list(range(len(edges))),9)
    return tokens


def replay(edges,tokens):
    pos=0
    stats=Counter(entries=0,branches=0,dead=0,pack=0,forced=0,maxdepth=0)
    def next_():
        nonlocal pos
        assert pos<len(tokens)
        t=tokens[pos]
        pos+=1
        assert isinstance(t,int) and t>=0
        return t
    def edge_():
        i=next_()
        assert i<len(edges)
        return edges[i]
    def check(avail,sel,k,depth):
        assert not avail&sel and (avail|sel)&UNIV==(avail|sel)
        stats['entries']+=1
        stats['maxdepth']=max(stats['maxdepth'],depth)
        forced=0
        n=next_()
        assert n<=avail.bit_count()
        for _ in range(n):
            r=edge_()&~sel
            assert r.bit_count()==1 and not r&forced and r&avail==r
            forced|=r
        stats['forced']+=n
        avail&=~forced
        tag=next_()
        if tag==0:
            assert avail.bit_count()<k
            stats['dead']+=1
            return
        if tag==1:
            disjoint=0
            n=next_()
            assert 0<n<=avail.bit_count()
            for _ in range(n):
                r=edge_()&~sel
                assert r and r&avail==r and not r&disjoint
                disjoint|=r
            assert avail.bit_count()-n<k
            stats['pack']+=1
            return
        assert tag==2 and k>0
        x=next_()
        assert 0<=x<27 and avail&(1<<x)
        b=1<<x
        stats['branches']+=1
        check(avail&~b,sel|b,k-1,depth+1)
        check(avail&~b,sel,k,depth+1)
    check(UNIV^1,1,9,0)
    assert pos==len(tokens)
    return dict(stats)


def pack12(tokens):
    assert all(0<=t<4096 for t in tokens)
    out=bytearray()
    it=iter(tokens)
    for a,b in zip(it,it):
        out.extend((a&255,(a>>8)|(b&15)<<4,b>>4))
    if len(tokens)%2:
        a=tokens[-1]
        out.extend((a&255,a>>8))
    return bytes(out)


if __name__=='__main__':
    E=roster()
    T=emit(E)
    S=replay(E,T)
    assert S==dict(entries=22677,branches=11338,dead=1939,pack=9400,forced=21320,maxdepth=21)
    assert len(E)==3168 and len(T)==102972
    B=pack12(T)
    print('edges',len(E),'tokens',len(T),'packed_bytes',len(B),S,'packed_sha256',hashlib.sha256(B).hexdigest())
    if '--emit' in sys.argv:
        print(base64.b64encode(B).decode())
