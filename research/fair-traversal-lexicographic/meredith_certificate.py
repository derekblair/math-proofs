"""Exact orbits, local parity/connectivity, and literal Meredith product controls."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

E = [(0,1),(0,4),(0,5),(0,5),(1,2),(1,6),(1,6),(2,3),(2,7),(2,7),(3,4),(3,8),(3,8),(4,9),(4,9),(5,7),(5,8),(6,8),(6,9),(7,9)]
pairs = {e: [i for i,f in enumerate(E) if e==f] for e in E}
doubles = {i for v in pairs.values() if len(v)==2 for i in v}
A = [set() for _ in range(10)]
for u,v in E: A[u].add(v); A[v].add(u)
def extends(path):
    if len(path)==10: return path[-1] in A[0]
    return any(extends(path+[v]) for v in sorted(A[path[-1]]-set(path)))
assert not extends([0])
assert min(sum(((S>>u)^(S>>v))&1 for u,v in E) for S in range(1,1023))==4

def liftperm(f,swaps=()):
    p=list(range(20))
    for e,ii in pairs.items():
        jj=pairs[tuple(sorted(map(f,e)))]
        assert len(ii)==len(jj)
        for i,j in zip(ii,jj): p[i]=j
    for i,j in swaps: p[i],p[j]=p[j],p[i]
    assert sorted(p)==list(range(20))
    return tuple(p)

gens=[liftperm(lambda x:5*(x//5)+(x+1)%5), liftperm(lambda x:5*(1-x//5)+(2*x)%5)]
gens += [liftperm(lambda x:x,[(i,j)]) for v in pairs.values() if len(v)==2 for i,j in [v]]
ident=tuple(range(20)); group={ident}; frontier=[ident]
while frontier:
    p=frontier.pop()
    for g in gens:
        t=tuple(g[j] for j in p)
        if t not in group: group.add(t);frontier.append(t)
assert len(group)==640
assert {p[0] for p in group}==set(range(20))-doubles
assert {p[2] for p in group}==doubles

def check(N,edges,expected_deg=(2,4)):
    adj=[[] for _ in range(N)]
    for i,(u,v) in enumerate(edges):
        adj[u].append((v,i));adj[v].append((u,i))
    assert all(len(a) in expected_deg for a in adj)
    vis={0};stack=[0]
    while stack:
        for v,_ in adj[stack.pop()]:
            if v not in vis:vis.add(v);stack.append(v)
    assert len(vis)==N
    return adj
D=Counter()
for mask,w in ((64025,Q(1,4)),(169274,Q(3,4))):
    check(10,[e for i,e in enumerate(E) if not (mask>>i)&1])
    assert mask.bit_count()==9
    for p in group:
        t=sum(1<<p[i] for i in range(20) if mask>>i&1)
        D[t]+=w/len(group)
assert sum(D.values())==1
assert all(sum(w for z,w in D.items() if z>>i&1)==Q(9,20) for i in range(20))
D=Counter({z:w*Q(20,81) for z,w in D.items()})
D[0]+=Q(61,81)
assert all(sum(w for z,w in D.items() if z>>i&1)==Q(1,9) for i in range(20))

I=list(product(range(4),range(4,7)))
cycles=[frozenset(product(P,C)) for P in combinations(range(4),2) for C in combinations(range(4,7),2)]
def options(port_dropped):
    if port_dropped:
        assert len(port_dropped)==2
        return [(frozenset((p,c) for p in port_dropped), Q(1,3)) for c in range(4,7)]
    return [(frozenset(),Q(5,7))]+[(s,Q(2,7*len(cycles))) for s in cycles]
ports=[[] for _ in range(10)]
for i,(u,v) in enumerate(E): ports[u].append(i);ports[v].append(i)
assert all(len(x)==4 for x in ports)
for v in range(10):
    marg=Counter()
    for mask,w in D.items():
        drop={p for p,j in enumerate(ports[v]) if mask>>j&1}
        for s,q in options(drop):
            check(7,[e for e in I if e not in s],(1,2,3,4))
            for p in range(4):
                assert (sum(e[0]==p and e not in s for e in I)+(p not in drop)) in (2,4)
            for c in range(4,7): assert sum(e[1]==c and e not in s for e in I) in (2,4)
            for e in s:marg[e]+=w*q
    assert all(marg[e]==Q(1,9) for e in I)
LINK=[(7*u+ports[u].index(i),7*v+ports[v].index(i)) for i,(u,v) in enumerate(E)]
BASE={tuple(sorted(e)) for e in LINK}|{(7*v+a,7*v+b) for v in range(10) for a,b in I}
assert len(BASE)==140

def expand(edges,rng):
    a=check(70,edges);stack=[0];tour=[];used=set()
    while stack:
        v=stack[-1]
        while a[v] and a[v][-1][1] in used:a[v].pop()
        if a[v]:
            u,i=a[v].pop();used.add(i);stack.append(u)
        else:tour.append(stack.pop())
    assert len(tour)==len(edges)+1 and tour[0]==tour[-1]
    tour=tour[:-1];counts=Counter(tour);flips=[rng.randrange(2) for _ in range(70)]
    seen=Counter();path=[]
    for v in tour:
        s=flips[v]
        path.extend([2*v+s,2*v+(s^1)] if counts[v]==1 else [2*v+(s^seen[v])])
        seen[v]+=1
    assert set(path)==set(range(140)) and len(path)==140
    for a,b in zip(path,path[1:]+path[:1]):
        assert a//2==b//2 or tuple(sorted((a//2,b//2))) in BASE
    return frozenset(tuple(sorted(e)) for e in zip(path,path[1:]+path[:1]))

rng=Random(287)
literal=0
for mask in D:
    for _ in range(20):
        edges=[e for i,e in enumerate(LINK) if not (mask>>i)&1]
        for v in range(10):
            op=options({p for p,j in enumerate(ports[v]) if mask>>j&1})
            s=rng.choices([s for s,q in op],[q for s,q in op])[0]
            edges.extend((7*v+a,7*v+b) for a,b in I if (a,b) not in s)
        assert len(expand(edges,rng))==140;literal+=1
print('group',len(group),'orbits',10,10,'distinct skeleton deletion masks with empty',len(D),
      'exact Meredith edge margins',140,'literal 140-vertex Hamilton cycles',literal)
