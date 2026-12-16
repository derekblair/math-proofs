from functools import lru_cache
from random import Random

@lru_cache(None)
def profile(t, stem, k):
    if isinstance(t,int):
        return {stem << (2*t)}
    a,b=tuple(i for i in (1,2,3) if i!=stem)
    return {u^v for p,q in ((a,b),(b,a)) for u in profile(t[0],p,k)
                 for v in profile(t[1],q,k)}

def realize_match(t,target,k,sparse):
    adj=[]; leaves=[[] for _ in range(k)]
    def add():
        adj.append(0); return len(adj)-1
    def connect(a,b):
        adj[a]|=1<<b; adj[b]|=1<<a
    def rec(t):
        a=add()
        if isinstance(t,int): leaves[t].append(a)
        else:
            for s in t: connect(a,rec(s))
        return a
    rec(t)
    for mark,group in enumerate(leaves):
        if target>>mark&1: group.append(add())
        if not sparse or len(group)<3:
            for i,a in enumerate(group):
                for b in group[i+1:]: connect(a,b)
        else:
            remaining=iter(group)
            connector=None
            for j in range(len(group)-2):
                prev=next(remaining) if connector is None else add()
                if connector is not None:connect(connector,prev)
                port=next(remaining)
                connector=next(remaining) if j==len(group)-3 else add()
                connect(prev,port);connect(port,connector);connect(connector,prev)
            assert next(remaining,None) is None
    if sparse: assert all(x.bit_count()<=3 for x in adj)
    @lru_cache(None)
    def pm(mask):
        if not mask:return True
        if mask.bit_count()%2:return False
        remaining=[j for j in range(len(adj)) if mask>>j&1]
        x=min(remaining,key=lambda i:(adj[i]&mask).bit_count())
        nm=mask^(1<<x)
        A=adj[x]&nm
        while A:
            y=A&-A
            if pm(nm^y):return True
            A^=y
        return False
    return pm((1<<len(adj))-1)

def low(g,k):
    return sum(1<<i for i in range(k) if g>>(2*i)&1)

def sample(n,k,rng):
    if n==1:return rng.randrange(k)
    a=rng.randrange(1,n)
    return (sample(a,k,rng),sample(n-a,k,rng))

rng=Random(63464)
tested=0
pairs=0
for n in range(1,11):
    for k in range(1,7):
        for _ in range(15):
            t=sample(n,k,rng)
            a={low(u,k) for u in profile(t,1,k)}
            b={v for v in range(1<<k) if realize_match(t,v,k,False)}
            c={v for v in range(1<<k) if realize_match(t,v,k,True)}
            assert a==b==c,(t,k,a,b,c)
            tested+=1
            pairs+=1<<k
print(f'PASS {tested} literal profiles, {pairs} first-coordinate parity targets')
