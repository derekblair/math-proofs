from itertools import product
from functools import lru_cache
from random import Random

def put(d,key,val):
    if val > d.get(key,-1): d[key]=val
def introduce(D,v):
    R={}
    for (flags,order),score in D.items():
        put(R,(flags+((v,0),),order),score)
        for i in range(len(order)+1):
            put(R,(flags+((v,1),),order[:i]+(v,)+order[i:]),score)
    return R
def edge(D,l,r):
    R={}
    for (flags,order),score in D.items():
        f=dict(flags)
        if not f[l] or not f[r]:
            put(R,(flags,order),score)
        elif order.index(r)<order.index(l):
            put(R,(flags,order),score)
        elif f[l]==f[r]==1:
            put(R,(tuple((v,2 if v in (l,r) else s) for v,s in flags),order),score+1)
    return R
def forget(D,v):
    R={}
    for (flags,order),score in D.items():
        if dict(flags)[v]!=1:
            put(R,(tuple((x,s) for x,s in flags if x!=v),tuple(x for x in order if x!=v)),score)
    return R
def join(A,B):
    R={}
    buckets={}
    for (flags,order),score in B.items():
        key=(tuple(v for v,s in flags if s),order)
        buckets.setdefault(key,[]).append((flags,score))
    for (flags,order),score in A.items():
        for flags2,score2 in buckets.get((tuple(v for v,s in flags if s),order),()):
            if any(s==t==2 for (_,s),(_,t) in zip(flags,flags2)): continue
            put(R,(tuple((v,max(s,t)) for (v,s),(_,t) in zip(flags,flags2)),order),score+score2)
    return R
def run(a,b,edges,split):
    start={((),()):0}
    for u in range(a):start=introduce(start,u)
    def part(js):
        D=start
        for j in js:
            v=a+j; D=introduce(D,v)
            for i in range(a):
                if (i,j) in edges:D=edge(D,i,v)
            D=forget(D,v)
        return D
    if split is None:D=part(range(b))
    else:D=join(part(range(split)),part(range(split,b)))
    for u in range(a):D=forget(D,u)
    return D[((),())]
def oracle(a,b,edges):
    rows=[sum(1<<j for j in range(b) if (i,j) in edges) for i in range(a)]
    @lru_cache(None)
    def f(mask):
        return max([0]+[1+f(mask|r) for r in rows if r&~mask])
    return f(0)
cnt=0; joins=0
for a,b in ((1,1),(2,2),(2,3),(3,3)):
    pairs=list(product(range(a),range(b)))
    for bits in range(1<<len(pairs)):
        E={e for i,e in enumerate(pairs) if bits>>i&1}
        want=oracle(a,b,E)
        assert run(a,b,E,None)==want
        cnt+=1
        for s in range(1,b):
            assert run(a,b,E,s)==want,(a,b,E,s,want)
            joins+=1
rng=Random(20261208)
for it in range(100):
    a,b=4,4
    E={(i,j) for i,j in product(range(a),range(b)) if rng.randrange(2)}
    want=oracle(a,b,E)
    assert run(a,b,E,None)==want
    cnt+=1
    for s in (1,2,3):
        assert run(a,b,E,s)==want
        joins+=1
print(f'PASS: {cnt} graph/path DP cases, {joins} join decompositions against independent neighborhood-union recurrence')
