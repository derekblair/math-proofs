from collections import Counter

def honeycomb(label,k):
    marks=((0,0),(1,0),(0,1))
    return {(label,s,x,y):[(label,1-s,(x+(1-2*s)*u)%k,(y+(1-2*s)*v)%k)
                           for u,v in marks]
            for s in range(2) for x in range(k) for y in range(k)}

def signature(g):
    assert all(len(ns)==3 and len(set(ns))==3 and v not in ns
               and all(v in g[w] for w in ns) for v,ns in g.items())
    unseen={(v,w) for v,ns in g.items() for w in ns}
    counts=Counter()
    while unseen:
        first=next(iter(unseen));a,b=first;length=0
        while True:
            unseen.remove((a,b));length+=1
            ns=g[b];a,b=b,ns[(ns.index(a)+1)%3]
            if (a,b)==first:break
        counts[length]+=1
    reached=set();q=[next(iter(g))]
    while q:
        v=q.pop()
        if v in reached:continue
        reached.add(v);q.extend(set(g[v])-reached)
    assert len(reached)==len(g)
    return len(g),sum(counts.values())-len(g)//2,dict(counts)

def replace(g,v,old,new):
    ns=g[v];ns[ns.index(old)]=new

def sum_join(g,a,b):
    as_=g.pop(a)
    bs=g.pop(b)[::-1]
    for x,y in zip(as_,bs):
        replace(g,x,a,y);replace(g,y,b,x)

def truncate(g,v):
    ns=g.pop(v)
    for i,w in enumerate(ns):
        vi=('triangle',v,i)
        replace(g,w,v,vi)
        g[vi]=[w,('triangle',v,(i+1)%3),('triangle',v,(i+2)%3)]

k=9
for t in (1,2,4,7):
    g={}
    for j in range(t):g.update(honeycomb(j,k))
    for j in range(t-1):sum_join(g,(j,0,0,0),(j+1,0,4,4))
    for j in range(t):truncate(g,(j,0,7,0))
    n,chi,faces=signature(g)
    assert n==2*k*k*t+2 and chi==2-2*t
    assert faces=={l:c for l,c in {3:t,6:(k*k-9)*t+6,7:3*t,10:3*(t-1)}.items() if c}
    print(t,n,chi,sorted(faces.items()))
