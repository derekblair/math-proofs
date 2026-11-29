from spectra_dp import lengths_from_cactus
from itertools import combinations,product
from random import Random

def predicted(a, polygons, local):
    lengths=set()
    for ws in local:
        lengths.update(x+y for x,y in combinations(ws,2))
    for mask in range(1,1<<len(polygons)):
        chosen=[p for i,p in enumerate(polygons) if (mask>>i)&1]
        sites={chosen[0][0][0]}
        while True:
            enlarged=sites.union(*(vs for vs,ws in chosen if sites.intersection(vs)))
            if enlarged==sites:break
            sites=enlarged
        if any(not sites.intersection(vs) for vs,ws in chosen):continue
        d=[sum(v in vs for vs,ws in chosen) for v in range(a)]
        if max(d)>2:continue
        base=sum(sum(ws) for vs,ws in chosen)
        lengths.update(base+sum(wires) for wires in product(*(local[v] for v in range(a) if d[v]==1)))
    return lengths

def physical(a,p,local,r):
    g=[set() for _ in range(2*a)]
    def add(u,v,w):
        for _ in range(w-1):
            t=len(g);g.append({u});g[u].add(t);u=t
        assert v not in g[u]
        g[u].add(v);g[v].add(u)
    for v,ws in enumerate(local):
        for w in ws:add(2*v,2*v+1,w)
    for vs,ws in p:
        side=[r.randrange(2) for v in vs]
        for i,v in enumerate(vs):
            j=(i+1)%len(vs);add(2*v+side[i],2*vs[j]+1-side[j],ws[i])
    return g

def direct(g):
    out=set()
    def visit(s,v,used):
        for w in g[v]:
            if w==s and len(used)>2:out.add(len(used))
            if w>s and w not in used:visit(s,w,used|{w})
    for s in range(len(g)):visit(s,s,{s})
    return out

r=Random(169)
compared=0
for _ in range(160):
    a=1;p=[];inc=[0]
    for k in range(r.randrange(1,5)):
        pivot=r.choice([v for v in range(a) if inc[v]<3])
        d=r.randrange(2,6);vs=[pivot]+list(range(a,a+d-1))
        a+=d-1;inc[pivot]+=1;inc.extend([1]*(d-1))
        p.append((vs,[r.randrange(1,4) for _ in vs]))
    local=[r.sample([1,2,3,4],3-d) for d in inc]
    expected=predicted(a,p,local)
    assert lengths_from_cactus(p,local)==expected
    assert direct(physical(a,p,local,r))==expected
    compared+=len(expected)
print('cactus controls:',160,'spectral lengths:',compared)
