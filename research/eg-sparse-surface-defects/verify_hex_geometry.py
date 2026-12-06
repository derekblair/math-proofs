from collections import Counter
from itertools import combinations

def norm(v):
    x,y=v
    return max(abs(x),abs(y),abs(x+y))

def det(v,w):return v[0]*w[1]-v[1]*w[0]
def mult(w,v):
    if det(v,w):return False
    k=0 if v[0] else 1
    return w[k]%v[k]==0

table={
 (3,0):('01012102',3),
 (2,1):('01210202',4),
 (4,0):('01010101',0),
 (3,1):('01010102',3),
 (2,2):('01020102',2),
}
assert {tuple(sorted([x,y],reverse=True))
        for x in range(5) for y in range(5)
        if 3<=norm((x,y))<=4}==table.keys()
shifts=[(0,0),(1,0),(0,1)]
for v,(w,D) in table.items():
    p=[(0,0)]
    for i,c in enumerate(map(int,w)):
        x,y=p[-1];u,t=shifts[c];sign=(-1)**i
        p.append((x+sign*u,y+sign*t))
    assert len(w)==8 and all(a!=b for a,b in zip(w,w[1:]+w[:1]))
    assert mult(p[-1],v)
    ds=[(x-u,y-t) for s in (p[:-1:2],p[1:-1:2])
        for (x,y),(u,t) in combinations(s,2)]
    assert len(ds)==12 and not any(mult(d,v) for d in ds)
    assert max(abs(det(v,d)) for d in ds)==D
    print(v,w,D,p[-1])

# Plane coordinates correspond to Euclidean coordinates (sqrt(3)*x/2,y/2).
offsets=((0,2),(1,1),(1,-1),(0,-2),(-1,-1),(-1,1))
centers=((0,0),(2,0),(1,3),(-2,0))
edges=Counter()
for x,y in centers:
    vs=[(x+u,y+v) for u,v in offsets]
    for a,b in zip(vs,vs[1:]+vs[:1]):edges[tuple(sorted((a,b)))]+=1
boundary=[e for e,k in edges.items() if k==1]
adj={a:set() for e in boundary for a in e}
for a,b in boundary:
    adj[a].add(b);adj[b].add(a)
assert len(adj)==16 and all(len(a)==2 for a in adj.values())
seen=set();q=[next(iter(adj))]
while q:
    a=q.pop()
    if a in seen:continue
    seen.add(a);q.extend(adj[a]-seen)
assert len(seen)==16
assert all(3*(u-x)**2+(v-y)**2==4 for (u,v),(x,y) in boundary)
furthest=max(3*(x-1)**2+(y-1)**2 for e in edges for x,y in e)
assert furthest<64
print('hex border C16 and max squared radius numerator:',furthest)
