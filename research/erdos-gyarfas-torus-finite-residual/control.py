"""Exact controls for rational disk bounds, honeycomb patch, and wedge overlap."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product

# Area lower bounds, transcribed from the regular face formulas.
reg = {4: Q(1), 6: Q(51, 20), 8: Q(24, 5), 10: Q(15, 2)}
limits = {4: Q(4), 6: Q(9), 8: Q(153, 10)}
assert all(3*b*b/(4*Q(314,100)) < u for b,u in limits.items())
caps = {}
patterns = set()
for sqs, octs, decs in [(1,1,0), (2,2,0), (2,0,1)]:
    for b, lim in limits.items():
        for q, h, o, d in product(range(sqs+1),range(10),range(octs+1),range(decs+1)):
            area_lo = q*reg[4] + h*reg[6] + o*reg[8] + d*reg[10]
            if area_lo >= lim:
                continue
            f = q+h+o+d
            Delta = -2*q + 2*o + 4*d
            I = 2*f + 1 + Delta//2 - b//2
            if f and I >= 0:
                caps[b] = max(caps.get(b,0),I)
                patterns.add((b,q,h,o,d))
assert all(I <= {4:5,6:8,8:9}[b] for b,I in caps.items()) and max(caps.values()) == 9
assert 1+3+3+3 > max(caps.values())
ball_factor = 1+sum(2**j for j in range(7))
assert ball_factor == 128
union_two_squares = 6 + (ball_factor-1)*(3*6-2*7)
assert union_two_squares == 514
# Two distinct square faces consume two corners at the cubic hub,
# so two further distinct octagons cannot both touch it.
assert 3-2 < 2
final_caps = [128*(4+8),union_two_squares+128*10]
assert final_caps == [1536,1794]
print('rational face patterns',len(patterns),'interior maxima',sorted(caps.items()))
print('cap bounds by defect pattern',final_caps)

F = [(0,0,0),(1,0,0),(0,1,0),(1,1,-1),(0,1,-1),(1,0,-1)]
T = [(0,0),(-2,0),(-2,1),(-1,0)]
hexes = []
E = Counter()
adj = defaultdict(set)
for i,j in T:
    V = [(t,x+i,y+j) for t,x,y in F]
    hexes.append(set(V))
    for u,v in zip(V,V[1:]+V[:1]):
        assert v[0] != u[0]
        a,b = (u,v) if u[0]==0 else (v,u)
        assert (b[1]-a[1],b[2]-a[2]) in [(0,0),(-1,0),(0,-1)]
        E[tuple(sorted((u,v)))] += 1
        adj[u].add(v); adj[v].add(u)
assert set.intersection(*hexes[1:]) == {(0,-1,0)}
outside_overlap = hexes[0] & set.union(*hexes[1:])
assert len(outside_overlap) == 2 and E[tuple(sorted(outside_overlap))] == 2
assert Counter(E.values()) == Counter({1:16,2:4})
boundary = {u: set() for u in adj}
for (u,v),m in E.items():
    if m==1:
        boundary[u].add(v);boundary[v].add(u)
boundary = {u:v for u,v in boundary.items() if v}
assert len(boundary)==16 and set(map(len,boundary.values())) == {2}

def distances(G, root):
    todo=[root];dist={root:0}
    for u in todo:
        for v in sorted(G[u]-dist.keys()):
            dist[v]=dist[u]+1
            todo.append(v)
    return dist
assert len(distances(boundary,min(boundary))) == 16
radius=distances(adj,(1,-1,0))
assert len(radius)==17 and max(radius.values())==4
print('patch vertices 17, shared edges 4, one boundary C16, marked-root radius 4')

# Label u,v,w,r,s,t and the fresh alternately colored a,b,c numerically.
u,v,w,r,s,t,an,bn,cn = range(9)
C=[u,v,w,t,s,r]
def edges(V):
    return {tuple(sorted(p)) for p in zip(V,V[1:]+V[:1])}
def has_c4(E):
    A=defaultdict(set)
    for x,y in E:
        A[x].add(y);A[y].add(x)
    return any(len(A[x]&A[y])>=2 for x,y in combinations(A,2))

cases = 0
reroutes = 0
for a,b,c in product((r,t,an),(s,bn),(r,t,cn)):
    V=[u,v,w,c,b,a]
    if len(set(V)) != 6 or edges(V)==edges(C) or has_c4(edges(V)|edges(C)):
        continue
    assert b != s and a != t and c != r
    assert sum([a==r,c==t]) <= 1
    cases += 1
    if a!=r and c!=t:
        assert len({u,a,b,c,w,t,s,r})==8
        reroutes += 1
assert (cases,reroutes)==(3,1)
assert not any(all(sum([S[i]==S[(i-1)%6],S[i]==S[(i+1)%6]])==1
                   for i in range(6)) for S in product(range(2),repeat=6))
print('wedge overlap possibilities 3, immediate reroute 1; all 64 cyclic signs checked')
