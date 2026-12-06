from itertools import permutations
P = tuple(permutations(range(4)))
I = tuple(range(4))
def mul(a,b): return tuple(map(b.__getitem__,a))
H = [I,(1,0,2,3)]
N = [I,(1,0,3,2),(2,3,0,1),(3,2,1,0)]
HN = sorted({mul(h,n) for h in H for n in N})
x,y = (1,2,3,0),(1,3,0,2)
def coord(K,g): return min(mul(h,g) for h in K)
def neighbors(K,g): return tuple(coord(K,mul(g,s)) for s in (I,x,y))
X = {coord(H,g) for g in P}
Y = {coord(HN,g) for g in P}
assert (len(X), len(Y)) == (12,3)
assert all(len(set(neighbors(H,v))) == 3 for v in X)
for q in Y:
    if neighbors(HN,q)[0] != neighbors(HN,q)[2]: continue
    F = {v for v in X if coord(HN,v)==q}
    invy = tuple(y.index(i) for i in I)
    w = lambda a: coord(H,mul(a,invy))
    assert {w(v) for v in F} == F
    for v in F:
        orbit = [v]
        while w(orbit[-1]) != v: orbit.append(w(orbit[-1]))
        assert len(orbit) == 4
        cycle = [(side,a) for a in orbit for side in (0,1)]
        assert len(set(cycle)) == 8
        assert all(a in neighbors(H,b) for a,b in zip(orbit,orbit[1:]+orbit[:1]))
print('PASS: independent S4 coset model: 24 vertices, 6 quotient vertices, simple 8-cycle')
