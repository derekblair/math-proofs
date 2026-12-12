from itertools import combinations_with_replacement as multisets

P = (4, 8, 16)
def lift(d, j):
    assert 0 <= j <= d
    return tuple(k for k in P if 2*d-j <= k <= 3*d-2*j)
def allowed(d):
    return [j for j in range(min(d, 5)+1) if not lift(d,j)]

A = [allowed(d) for d in range(3,11)]
assert A == [[1,3],[3],[0,1,4,5],[2,3],[3,4,5],[5],[0,1],[0,1,2,3]]
lifts = {
    "meeting triangles": (4, (0,1,2), 8),
    "adjacent squares": (6, (4,5), 8),
    "square-heptagon and pentagon-hexagon": (9, range(2,6), 16),
    "square-octagon": (10, (5,), 16),
    "square-triangle": (5, (3,), 8),
    "heavy pentagon-triangle": (6, (4,5), 8),
    "light pentagon-triangle": (6, (1,), 16),
    "triangle-hexagon with two unmarked": (7, (2,), 16),
    "triangle-hexagon-hexagon": (9, (3,4), 16),
    "hexagon-hexagon with at least four unmarked": (10, (4,5), 16),
    "eight-cycle with at most four unmarked": (8, range(5), 16),
}
for d,us,k in lifts.values():
    for u in us:
        assert k in lift(d,u)
assert not lift(8,5)

def cost(d): return 4*d-30
def cap(d): return max(allowed(d))
def lists(C):
    return [D for m in range(C//6+1)
            for D in multisets(range(9,(C+30)//4+1),m)
            if sum(map(cost,D)) <= C]
def budget(T, Q=0, S=0, R=0, a=0, I=None):
    if I is None:I = 3*T
    return 15*T+I+14*Q+2*S-2*R-30+2*a
def pent(T, Q, S, R, D):
    return 6-3*T-2*Q+S+2*R+sum(d-6 for d in D)

assert [budget(0,S=5,a=5),budget(0,Q=1,a=5),budget(1,S=5)] == [-10,-6,-2]
assert lists(budget(1,Q=1)) == [()]
assert pent(1,1,0,0,())==1 and 1+1+1+1 < 5
q2 = [D for D in lists(budget(2,Q=1)) if sum(d>=10 for d in D)>=2]
assert q2==[(10,10)] and sum(map(cap,q2[0]))==6<8

B2 = budget(2,S=1,I=6)
assert B2==8 and lists(B2)==[(),(9,)]
assert 2+cap(9)==3<4

B3 = budget(3,I=4)
T3 = [D for D in lists(B3) if len(D)!=1]
assert T3==[(),(9,9),(9,10),(9,9,9)]
assert max(sum(map(cap,D)) for D in T3) + 1 == 5 < 6
for (d,) in [D for D in lists(B3) if len(D)==1]:
    for b in range(3):
        assert 3+b+1+pent(3,0,0,0,(d,)) == d+b-5 <= d-3

# For T=4,5, a T without P neighbor needs m>=3; but the
# bipartite bound plus Euler yields 7m <= 8T-20+2I <= 4T.
assert all(2*(5-t)<t and 8*t-20+4*(5-t)==4*t<21 for t in (4,5))

print("11 local lift families; all are exact")
print("T=2 square long profile", q2, "cap 6 < required 8")
print("T=3 non-single long profiles", T3, "cap with hexagon 5 < required 6")
print("T=4 or 5: projective bipartite bound m <= 2, but m >= 3")
print("five-unmarked: zero surviving branches")
