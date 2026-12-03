#!/usr/bin/env python3
"""Exact independent search with literal verification of higher-arity cuts."""
import itertools,json,os,sys
from pathlib import Path
from fixed_verify import base,graph,normalize

S=7;N=34
dyadic=(4,8,16,32)
A=graph(base())
overlap={normalize(*t)for t in base()}
MODEL=int(os.getenv("EG_LAST_GAIN","3"))
EXPECTED={3:(1840,1178,445954),5:(1842,1176,448027)}[MODEL]

def validate(rows):
    for k,S0,C in rows:
        T={tuple(t)for t in S0}
        assert T and all(t==normalize(*t)for t in T)
        assert all(4<=a<b<N and 0<=g<S for a,b,g in T)
        assert len({v for a,b,g in T for v in (a,b)})==2*len(T)
        assert not T&overlap
        B=graph(T);assert not A.keys()&B.keys()
        assert k in dyadic and len(C)==len(set(C))==k and all(0<=u<N*S for u in C)
        used=set()
        for u,v in zip(C,C[1:]+C[:1]):
            e=tuple(sorted((u,v)))
            if e not in A:used.add(B[e])
        assert used==T
        yield tuple(sorted(T))


def read(name):
    return [json.loads(line)for line in Path(name).read_text().splitlines()]


def setup(unary,binpath):
    U=list(validate(unary))
    assert all(len(x)==1 for x in U)
    blocked={x[0]for x in U}
    assert len(U)==len(blocked)==EXPECTED[0]
    pool=[(a,b,g)for a,b in itertools.combinations(range(4,N),2) for g in range(S)
          if (a,b,g) not in blocked|overlap]
    assert len(pool)==EXPECTED[1]
    index={t:j for j,t in enumerate(pool)}
    incident=[0]*N
    for j,(a,b,_)in enumerate(pool):
        incident[a]|=1<<j;incident[b]|=1<<j
    incompatible=[incident[a]|incident[b]for a,b,_ in pool]
    count=0
    for row in open(binpath):
        a,b,x,c,d,y,k=map(int,row.split())
        assert k in dyadic and len({a,b,c,d})==4
        i=index[a,b,x];j=index[c,d,y]
        assert not incompatible[i]>>j&1
        incompatible[i]|=1<<j;incompatible[j]|=1<<i
        count+=1
    assert count==EXPECTED[2]
    return pool,index,incident,incompatible


def decide(base,clauses):
    pool,index,incident,incompatible=base
    annotated=[[]for _ in pool]
    for j,C in enumerate(clauses):
        u=[index[t]for t in C]
        assert len(u)>=3
        m=sum(1<<i for i in u)
        for i in u:annotated[i].append((m,j))
    why=set();calls=0
    def go(covered,choices,picked):
        nonlocal calls
        calls+=1
        if covered==(1<<N)-(1<<4):return True
        active=[choices&incident[v]for v in range(N-1,3,-1)if not covered>>v&1]
        B=min(active,key=int.bit_count)
        while B:
            bit=B&-B;B-=bit
            j=bit.bit_length()-1
            put=picked|bit
            use=choices&~incompatible[j]
            for m,k in annotated[j]:
                missing=m&~put
                if not missing:
                    why.add(k)
                    break
                if (missing&use)==missing and missing&(missing-1)==0:
                    why.add(k)
                    use^=missing
            else:
                a,b,_=pool[j]
                if go(covered|(1<<a)|(1<<b),use,put):return True
        return False
    ok=go(0,(1<<len(pool))-1,0)
    return ok,calls,why


if __name__=="__main__":
    assert len(sys.argv) in (4,5)
    B=setup(read(sys.argv[1]),sys.argv[2])
    D=read(sys.argv[3]);C=list(validate(D))
    ok,n,W=decide(B,C)
    assert not ok,"candidate across all certified obstructions"
    print(len(C),"witness clauses;",n,"exact search nodes;",len(W),"used clauses")
    if len(sys.argv)>4:
        keep=[v for i,v in enumerate(D)if i in W]
        Path(sys.argv[4]).write_text("".join(json.dumps(r,separators=(",",":"))+"\n" for r in keep))
        ok,n,W=decide(B,list(validate(keep)))
        assert not ok
        print("reduced",len(keep),"validated witness clauses;",n,"exact search nodes")
