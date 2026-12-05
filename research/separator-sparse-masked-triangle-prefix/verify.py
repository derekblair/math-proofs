"""Exact arithmetic replays for the certified separator products."""
from fractions import Fraction as F
from itertools import combinations,product
from random import Random

def setup(parent,owner):
    # Group labels in parent-before-child order.
    assert parent[0] is None
    paths=[]
    for i,p in enumerate(parent):
        assert i==0 or 0<=p<i
        paths.append((paths[p] if p is not None else ())+ (i,))
    assert all(0<=g<len(parent) for g in owner.values())
    def comparable(x,y):
        g,h=owner[x],owner[y]
        return g in paths[h] or h in paths[g]
    return paths,comparable

def sparse(A,B,Q,parent,owner,threshold=-1):
    paths,comparable=setup(parent,owner)
    adj={v:set() for v in owner}
    for x,y in list(A)+list(B)+list(Q):
        assert x[0]<y[0] and comparable(x,y)
        adj[x].add(y); adj[y].add(x)
    low={x for x in adj if len(adj[x])<=threshold}
    out=dict.fromkeys(Q,0)
    peeled=0
    for v in sorted(low):
        for p,q in combinations(sorted(adj[v]),2):
            if p not in adj[q]: continue
            u,w,x=sorted([v,p,q])
            if v!=min(set((u,w,x))&low): continue
            out[u,x]+=A[u,w]*B[w,x]
            peeled+=1
    unmarked_outputs=0
    for g,path in enumerate(paths):
        ro,mi,co=([v for v in owner if v[0]==s and v not in low and owner[v] in path]
                  for s in range(3))
        loc=[w for w in mi if owner[w]==g]
        # Actual reference forms all outputs, including unmarked outputs.
        full={(u,v): sum(A.get((u,w),0)*B.get((w,v),0) for w in mi)
              for u,v in product(ro,co)}
        only_loc={(u,v):sum(A.get((u,w),0)*B.get((w,v),0) for w in loc)
                  for u,v in product(ro,co)}
        for u,v in full:
            if (u,v) not in Q:
                unmarked_outputs+=1
                continue
            out[u,v]+=full[u,v] if g in (owner[u],owner[v]) else only_loc[u,v]
    return out,peeled,unmarked_outputs

def literal(A,B,Q,owner):
    return {(u,v):sum(A.get((u,w),0)*B.get((w,v),0) for w in owner if w[0]==1)
            for u,v in Q}

def prefix_by_bag(initial, events,parent,owner):
    paths,comparable=setup(parent,owner)
    assert all(comparable(*e) for e in initial)
    assert all(comparable(u,v) for u,v,d in events)
    out=[0]*len(events)
    copies=0
    def local_delta(G,u,v,d,allowed):
        return d*sum(G.get(frozenset((u,w)),0)*G.get(frozenset((w,v)),0)
                     for w in allowed if w not in (u,v))
    for g,path in enumerate(paths):
        bag={v for v,h in owner.items() if h in path}
        old={v for v in bag if owner[v]!=g}
        G={e:a for e,a in initial.items() if e<=bag}
        for i,(u,v,d) in enumerate(events):
            e=frozenset((u,v))
            if not e<=bag: continue
            copies+=1
            out[i]+=local_delta(G,u,v,d,bag)
            if e<=old:
                out[i]-=local_delta(G,u,v,d,old)
            G[e]=G.get(e,0)+d
    want_copies=sum(sum(g in p for p in paths)
                    for u,v,d in events for g in [max((owner[u],owner[v]),key=lambda h:len(paths[h]))])
    assert copies==want_copies
    def total(G):
        return sum(G.get(frozenset((u,v)),0)*G.get(frozenset((v,w)),0)*G.get(frozenset((w,u)),0)
                   for u,v,w in combinations(owner,3))
    G=initial.copy()
    last=total(G)
    for i,(u,v,d) in enumerate(events):
        e=frozenset((u,v))
        G[e]=G.get(e,0)+d
        now=total(G)
        assert out[i]==now-last
        last=now
    return out,copies

def explicit():
    u,v=(0,0),(2,0)
    w0,w1,w2=(1,0),(1,1),(1,2)
    unmarked=(2,1)
    owner={u:0,v:0,w0:0,w1:1,w2:2,unmarked:1}
    parent=[None,0,0]
    A={(u,w0):F(1),(u,w1):F(2,3),(u,w2):F(-4,3)}
    B={(w0,v):F(1),(w1,v):F(6),(w2,v):F(3),(w1,unmarked):F(2)}
    out,peeled,spill=sparse(A,B,{(u,v)},parent,owner)
    assert out=={(u,v):1} and peeled==0 and spill
    out,peeled,_=sparse(A,B,{(u,v)},parent,owner,2)
    assert out=={(u,v):1} and peeled==2
    ini={frozenset(e):a for e,a in (A|B).items()}
    out,copies=prefix_by_bag(ini,[(u,v,1),(u,w1,F(-2,3)),(u,v,-1)],parent,owner)
    assert out==[1,-4,3] and copies==7
    try:
        sparse(A,B|{(w2,unmarked):1},{(u,v)},parent,owner)
    except AssertionError:
        pass
    else:
        raise AssertionError('forged incomparable support edge accepted')

def random_cases():
    rng=Random(9839341)
    checked_prefix=0
    for _ in range(150):
        n=rng.randint(3,10)
        parent=[None]+[rng.randrange(i) for i in range(1,rng.randrange(2,8))]
        owner={(i%3,i):rng.randrange(len(parent)) for i in range(n)}
        _,comparable=setup(parent,owner)
        def val():
            return F(rng.choice([-3,-2,-1,1,2,3]),rng.randint(1,5))
        def pairs(s,t):
            return [(u,v) for u,v in product(owner,repeat=2)
                    if u[0]==s and v[0]==t and comparable(u,v)]
        A={e:val() for e in pairs(0,1) if rng.random()<.65}
        B={e:val() for e in pairs(1,2) if rng.random()<.65}
        Q={e for e in pairs(0,2) if rng.random()<.7}
        for d in (-1,0,1,2,3,4):
            assert sparse(A,B,Q,parent,owner,d)[0]==literal(A,B,Q,owner)
        poss=[e for u,v in [(0,1),(0,2),(1,2)] for e in pairs(u,v)]
        if poss:
            events=[(*rng.choice(poss), val()) for _ in range(25)]
            prefix_by_bag({frozenset(e):a for e,a in (A|B).items()},events,parent,owner)
            checked_prefix+=1
    return checked_prefix
if __name__=='__main__':
    explicit()
    print(f'PASS 900 exact weighted mask/peel cases; {random_cases()} signed prefix sequences; ancestor joins, forged-certificate rejection')
