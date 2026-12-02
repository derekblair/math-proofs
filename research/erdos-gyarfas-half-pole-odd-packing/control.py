#!/usr/bin/env python3
"""Concrete C4-free tangled pole; fails the all-dyadic-free premise at C8."""

from itertools import combinations, permutations

def adjacency(edges, vertices=()):
    a={u:set() for u in vertices}
    for u,v in edges:
        a.setdefault(u,set()).add(v)
        a.setdefault(v,set()).add(u)
    return a

def reached(a, source, omit=()):
    seen=set(omit)
    todo=[source]
    while todo:
        u=todo.pop()
        if u not in seen:
            seen.add(u)
            todo.extend(a[u]-seen)
    return seen-set(omit)

def cycle(a, n, avoid=()):
    avoid=set(avoid)
    def visit(start,path):
        if len(path)==n:
            return tuple(path) if start in a[path[-1]] else None
        for v in sorted(a[path[-1]]-avoid-set(path)):
            if v>start:
                hit=visit(start,path+[v])
                if hit: return hit
        return None
    return next((x for u in sorted(set(a)-avoid) if (x:=visit(u,[u]))),None)

# Heawood/Fano Levi graph: translates of the (7,3,1) difference set.
E={(i,7+j) for i in range(7) for j in range(7) if (i-j)%7 in {0,1,3}}
assert len(E)==21
one=(0,7)
modified=None
for two in sorted(E):
    if set(one)&set(two): continue
    for left,right in [(one[0],two[1]),(two[0],one[1])]:
        ports=(set(one)|set(two))-{left,right}
        X=E-{one,two}
        # Portals opposite color, but nonadjacent.  Patch biconnected.
        if tuple(sorted(ports)) in X: continue
        A=adjacency(X,range(14))
        if all(len(reached(A,next(i for i in A if i!=z),[z]))==13 for z in A):
            modified=(X,left,right,ports); break
    if modified: break
assert modified
edges=set()
anchor=set(range(5))
gadget_owner={}
portals=None
for g,(i,j) in enumerate(combinations(range(5),2)):
    off=5+14*g
    if g==0:
        X,x,y,P=modified
        portals={off+p for p in P}
    else:
        X,x,y=E-{one},*one
    edges.update((off+p,off+q) for p,q in X)
    edges.update([(i,off+x),(j,off+y)])
    gadget_owner.update({v:(i,j) for v in range(off,off+14)})
a=adjacency(edges)
assert len(a)==145
assert {x for x in a if len(a[x])==2}==portals
assert all(len(a[u])==4 for u in anchor)
assert all(len(a[u])==3 for u in set(a)-anchor-portals)
s,t=sorted(portals)
assert t not in a[s] and not a[s]&a[t]
assert all(len(reached(a,next(x for x in a if x!=u),[u]))==144 for u in a)
assert cycle(a,4) is None
c8=cycle(a,8)
assert c8

# Each odd cycle traverses >=3 anchors: a cycle inside any single
# gadget is even, and a simple cycle traversing any gadgets induces
# a simple cycle of K5, since there is only one gadget per anchor pair
# and no way to step to a different gadget without crossing an anchor.
# Hence two disjoint odd cycles would use >=6 anchors. Independently
# build an odd cycle avoiding every one selected vertex by using a
# permitted core triangle; every gadget entrance-exit path is odd,
# plus two links of the same total parity. Also avoid both portals.
def triangle_avoiding(u=None, skip_edge=None):
    for tri in combinations(sorted(anchor-{u}),3):
        es=tuple(combinations(tri,2))
        if u in gadget_owner and gadget_owner[u] in es: continue
        if skip_edge in es: continue
        return tri
    raise AssertionError("expected a surviving odd lifted triangle")
for u in a:
    triangle_avoiding(u)
assert triangle_avoiding(skip_edge=(0,1))
print(f"order={len(a)} portals={sorted(portals)} C8={c8}; C4-free, biconnected, tangled by five anchors")

# Exhaust the tiny local twig branch independently via bipartite colors.
seam=set(range(3))
for I,J in permutations(sorted(combinations(sorted(seam),2)),2):
    assert not any(
        c[I[0]]==c[I[1]]!=c[next(iter(seam-set(I)))]
        and c[J[0]]==c[J[1]]!=c[next(iter(seam-set(J)))]
        for c in [(i>>0&1,i>>1&1,i>>2&1) for i in range(8)])
print("six ordered different-pair twig obstructions checked")
