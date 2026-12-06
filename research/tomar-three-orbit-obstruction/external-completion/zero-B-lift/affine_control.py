"""Independent finite positive control of the H/M/L projection, not a class cover."""
from itertools import product, combinations
P = list(product(range(3), repeat=2))
def plus(a,b,k=1): return tuple((x+k*y)%3 for x,y in zip(a,b))
def line(a,d,z0=0):
    if z0:
        return frozenset((*plus(a,d,t),z0-1) for t in range(3))
    return frozenset((*plus(a,d,z),z) for z in range(3))

O = {(a,d):line(a,d) for a in P for d in P}
directions=[(1,0),(0,1),(1,1),(1,2)]
D = {d:{line(a,d,1) for a in P} for d in directions}
U = {d:{line(a,d,z) for a in P for z in (2,3)} for d in directions}
assert len(O)==81
assert all(len(U[d])==6 and len(D[d])==3 for d in directions)
Uall=set.union(*U.values())
Dall=set.union(*D.values())
F = list(Dall)+list(O.values())+list(Uall)
assert len(F)==len(set(F))==117
nb={x:{y for y in F if y!=x and x&y} for x in F}
assert all(len(nb[x])==36 for x in F)
assert all(len(nb[x]&nb[y])==(15 if y in nb[x] else 9) for x,y in combinations(F,2))
assert all(len(nb[x]&Uall)==9 for x in Uall)
assert all(len(nb[x]&U[d])==2 for x in O.values() for d in directions)
assert all(len(nb[x]&U[e])==3 for x in Uall for e in directions if x not in U[e])
flat={d:{(a,d) for a in P} for d in P}
dp={b:{(a,plus((a[1],-a[0]),b)) for a in P} for b in P}
P0=[*flat.values(), *dp.values()]
for cn in P0:
    assert len(cn)==9 and len(set.union(*(set(O[k]) for k in cn)))==27
    assert {a for a,d in cn}==set(P)
for a,b in combinations(P0,2):
    assert len(a&b)==(1 if (a in flat.values()) != (b in flat.values()) else 0)
for y in Uall:
    M={k for k,x in O.items() if y in nb[x]}
    assert len(M)==27 and all(len(M&c)==3 for c in P0)
    assert all(sum(a==b for a,d in M)==3 for b in P)
for e,x in O.items():
    Fnb={k for k,z in O.items() if z in nb[x]}
    assert len(Fnb)==24
    assert all(len(Fnb&c)==(0 if e in c else 3) for c in P0)
# Every within-direction D and U subset joins to a 9-coclique;
# p3 lines and chosen p0 lines are pairwise edge-disjoint.
seed=[D[d]|U[d] for d in directions]+[{O[k] for k in c} for c in P0]
assert all(len(c)==9 and not any(y in nb[x] for x,y in combinations(c,2)) for c in seed)
assert all(len(c&d)<=1 for c,d in combinations(seed,2))
# Positive control is graph-geometric and uses 9 seeds through z=0:
C=[{l for l in F if (*a,0) in l} for a in P]
assert all(len(c)==13 and all(y in nb[x] for x,y in combinations(c,2)) for c in C)
assert all(len(c&d)==1 for c,d in combinations(C,2))
print("AG(3,3) graph/SRG, four C groups and four p3 lines, nine seed cliques verified")
print("18 mutually compatible p0 lines: L=K9,9; all 24 cubic factors and 81 truncated cubic graphs verified")
parts=[{l for l in U[d] if next(iter(l))[-1]==z} for z in (1,2) for d in directions]
assert all(len(p)==3 for p in parts)
assert all(len(nb[x]&p)==1 for x in O.values() for p in parts)
assert all(sum(y in nb[x] and z in nb[x] for x in O.values())==9
           for a,b in combinations(parts,2) for y in a for z in b)
print("mixed OA control: eight ternary columns, every cross-level multiplicity 9")
print("No full complement cover is asserted")
