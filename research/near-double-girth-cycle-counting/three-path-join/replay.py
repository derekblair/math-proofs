from collections import defaultdict, Counter
from itertools import product
from math import factorial
from random import Random
def graph(n,edges):
    G=[set() for _ in range(n)]
    for a,b in edges:G[a].add(b);G[b].add(a)
    return G
def simple_paths(G,k):
    def grow(p,S):
        if len(p)==k+1:yield p;return
        for v in G[p[-1]]-S:yield from grow(p+(v,),S|{v})
    for u in range(len(G)):yield from grow((u,),{u})
def features(p,e):
    # Joining identifiers encode both endpoint and the full ordered tuple.
    return {(0,u):1 for u in p if u!=e}|{
        (1,min(u,v),max(u,v)):-1 for u,v in zip(p,p[1:]) if u!=e and v!=e}
def coeffs(R):
    a=[1]
    for i in range(1,R+1):
        z=[0]*(len(a)+1)
        for j,v in enumerate(a):z[j]+=i*v;z[j+1]-=v
        a=z
    return a
def entries(p,R):
    a=features(p,p[0]);b=features(p,p[-1]);c=coeffs(R)
    for i,j in product(range(R+1),repeat=2):
        for x in product(a,repeat=i):
            for y in product(b,repeat=j):
                w=c[j]
                for z in y:w*=b[z]
                yield (p[0],x),(p[-1],y),w
def cubic_trace(A,B,C):
    idx=defaultdict(list)
    for (b,c),v in B.items():
        if v:idx[b].append((c,v))
    return sum(w*v*C[c,a] for (a,b),w in list(A.items()) if w for c,v in idx[b])
def audit_cap(T):
    R=0;bad=0;disconnected=0
    for i in range(3):
        A=T[i];B=T[(i+1)%3]
        idx=defaultdict(list)
        for b in B:idx[b[0]].append(b)
        for a in A:
            for b in idx[a[-1]]:
                e=a[-1];X=set(a)&set(b)-{e};W={z:set() for z in X}
                aa={frozenset((u,v)) for u,v in zip(a,a[1:]) if u!=e and v!=e}
                bb={frozenset((u,v)) for u,v in zip(b,b[1:]) if u!=e and v!=e}
                for u,v in aa&bb:W[u].add(v);W[v].add(u)
                q=0;S=set(X)
                while S:
                    q+=1;Q=[S.pop()]
                    while Q:
                        for v in W[Q.pop()]&S:S.remove(v);Q.append(v)
                af=features(a,e);bf=features(b,e)
                assert q==sum(af[z] for z in set(af)&set(bf))
                bad+=int(bool(X));disconnected+=int(q>1)
                R=max(R,q)
    return R,bad,disconnected
def count(G,h):
    T=[list(simple_paths(G,(h+i)//3)) for i in range(3)]
    R,bad,disconnected=audit_cap(T)
    E=[]
    for rows in T:
        W=Counter()
        for p in rows:
            for a,b,w in entries(p,R): W[a,b]+=w
        E.append(W)
    z=cubic_trace(*E)
    div=2*h*factorial(R)**3
    assert z%div==0
    return z//div,R,bad,disconnected
def brute(G,h):
    return sum(p[0] in G[p[-1]] for p in simple_paths(G,h-1))//(2*h)
cycle=lambda n:graph(n,[(i,(i+1)%n) for i in range(n)])
fixtures=[('C4',cycle(4),4),('C5',cycle(5),5),('C7',cycle(7),7),
 ('K4',graph(4,[(i,j) for i in range(4) for j in range(i)]),6),
 ('cube',graph(8,[(i,i^b) for i in range(8) for b in (1,2,4) if i<(i^b)]),8),
 ('Heawood',graph(14,[(i,7+(i+s)%7) for i in range(7) for s in (0,1,3)]),9)]
rng=Random(55411)
for i in range(24):
    n=6+i%3
    G=graph(n,[(a,b) for a in range(n) for b in range(a) if rng.randrange(6)<2])
    fixtures.append(('seeded-'+str(i),G,4+i%5))
comp=bad=pos=0
for label,G,h in fixtures:
    z,R,b,c=count(G,h)
    assert z==brute(G,h),(label,z)
    comp+=c;bad+=b;pos+=int(z>0)
    if not label.startswith('seeded'):print(label,h,z,R,b,c,flush=True)
assert comp>0 and bad>0
print(f'PASS {len(fixtures)} independent simple-cycle totals, {pos} positive; {bad} intersecting pair controls, {comp} with disconnected overlap')
