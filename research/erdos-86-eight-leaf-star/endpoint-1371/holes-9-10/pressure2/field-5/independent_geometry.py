#!/usr/bin/env python3
"""Second, solver-free audit: regenerate moments and propagate local constraints."""
from itertools import product
from functools import lru_cache
from pathlib import Path
from hashlib import sha256
import sys

@lru_cache(None)
def moment(i,j):
    n=128-i; E=328
    D=8*(128-j)-5*E+6*n
    other=(0,1,4,5,6,7,8)
    def grow(at,k,stack):
        if at==len(other):
            if k: return
            p=[0]*9
            for t,d in zip(other,stack):p[t]=d
            p[3]=E-2*n-sum((t-2)*p[t] for t in other)
            p[2]=n-p[3]-sum(stack)
            if min(p)<0:return
            assert sum(p)==n and sum(t*v for t,v in enumerate(p))==E
            assert sum(t*t*v for t,v in enumerate(p))==8*(128-j)
            C,r=divmod(8*j-sum(p[1::2]),2)
            if r==0 and C>=0 and C%2==0:yield C,tuple(p)
            return
        t=other[at]; d=(t-2)*(t-3)
        for a in range(k//d+1):yield from grow(at+1,k-d*a,(*stack,a))
    return tuple(grow(0,D,()))

NB=tuple(tuple(x^(1<<i) for i in range(8)) for x in range(256))
PAR=tuple(v.bit_count()%2 for v in range(256))
PM={n:tuple(product((-1,1),repeat=n)) for n in range(9)}

@lru_cache(None)
def accepts(ts,t):
    goal=(0,0) if t==-1 else (t,8)
    return any((sum(a),sum(b*s for b,s in zip(ts,a)))==goal for a in PM[len(ts)])

def census(path):
    a=Path(path).read_bytes()
    assert sha256(a).hexdigest()=='5b04e9f719783a50241269052eb889cc700db8e3b10c1be35d21313732c177b3'
    stream=iter(map(int,a.split()))
    assert next(stream)==216 and next(stream)==8
    for i in range(216):
        assert next(stream)==19
        W=[next(stream) for _ in range(19)]
        assert len(set(W))==19 and 0<=min(W)<=max(W)<256
        assert all((x^y).bit_count()>=3 for x,y in zip(W, W[1:])) # strengthened below
        assert all((x^y).bit_count()>=3 for k,x in enumerate(W) for y in W[k+1:])
        ev=sum(1-PAR[x] for x in W)
        if ev in (9,10):
            yield i,frozenset(x^(1 if ev==10 else 0) for x in W)
    assert next(stream,None) is None

def refute(holes,prof):
    D=[({-1} if x in holes else {t for t,q in enumerate(prof[PAR[x]]) if q and t%2==sum(y in holes for y in NB[x])})
       for x in range(256)]
    nodes=[tuple((x,*[y for y in NB[x] if y not in holes])) for x in range(256)]
    rounds=0
    while True:
        rounds+=1
        updates=0
        for ns in nodes:
            projection=[set() for _ in ns]
            for tup in product(*(D[y] for y in ns)):
                if accepts(tuple(sorted(tup[1:])),tup[0]):
                    for p,t in zip(projection,tup):p.add(t)
            if not projection[0]:return rounds,ns[0]
            for y,p in zip(ns,projection):
                updates+=len(D[y])-len(p);D[y]=p
        for s in (0,1):
            for t,m in enumerate(prof[s]):
                vs=[x for x in range(256) if PAR[x]==s and t in D[x]]
                forced=[x for x in vs if len(D[x])==1]
                if len(vs)<m or len(forced)>m:return rounds,256+s*10+t
                if len(vs)==m:
                    for x in vs:updates+=len(D[x])-1;D[x]={t}
                elif len(forced)==m:
                    for x in vs:
                        if len(D[x])>1:D[x].remove(t);updates+=1
        if not updates:return None

if __name__=='__main__':
    LL,RR=moment(9,10),moment(10,9)
    assert len(LL)==8 and len(RR)==1 and RR[0][0]==0
    # The only other zero-pressure profile has t=6 on the low shore.
    assert LL[0][0]==0 and LL[0][1][6]==1
    # There are only fields 2,3,4 on the high shore and t=6 has no signed
    # neighbor schema even before their global cardinalities are imposed.
    assert not any(accepts(tuple(sorted(row)),6) for row in product((2,3,4),repeat=8))
    labels=[i for i,(c,r) in enumerate(LL) if c==0 and i!=0]
    assert labels==[1,4,6,7]
    cnt=0
    miss=[]
    for case,H in census(sys.argv[1]):
        for l in labels:
            v=refute(H,(LL[l][1],RR[0][1]))
            print(case,l,v,flush=True)
            if v is None:miss.append((case,l))
            else:cnt+=1
    print('independently eliminated',cnt,'unresolved by propagation',miss)
    assert cnt+len(miss)==696
