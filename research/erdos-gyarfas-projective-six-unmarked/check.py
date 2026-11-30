from itertools import combinations

P=(4,8,16)
def lift(d,j):
    assert 0<=j<=d
    return tuple(k for k in P if 2*d-j<=k<=3*d-2*j)
def ok(d):
    return [j for j in range(min(d,6)+1) if not lift(d,j)]
assert [ok(d) for d in range(3,12)] == [
    [1,3],[3],[0,1,4,5],[2,3,6],[3,4,5],[5,6],
    [0,1,6],[0,1,2,3],[0,1,2,3,4,5]]
A=[
    (4,range(3),8),(5,[3],8),(6,[1],16),(6,[4,5],8),
    (7,[2],16),(7,[6],8),(8,range(5),16),(9,range(2,6),16),
    (10,[4,5,6],16),(11,[6],16)
]
for d,js,k in A:
    assert all(k in lift(d,j) for j in js)
assert not lift(8,5) and not lift(8,6)

# Exact set capacity checks; U labels are arbitrary.
U=set(range(6))
quadruples=list(map(set,combinations(U,4)))
assert all((len(a&b)>2)==bool((U-a)&(U-b)) for a,b in combinations(quadruples,2))
parts=[{0,1,2},{3,4,5}]
for j in (2,3,6):
    for V in map(set,combinations(U,j)):
        assert any(len(V&q)>2 or (V&q and 16 in lift(8,len(V|q)))
                   for q in parts)
for j in (3,4,5):
    for V in map(set,combinations(U,j)):
        assert any(V&q and (len(V&q)>2 or 16 in lift(9,len(V|q)))
                   for q in parts)
for V in map(set,combinations(U,3)):
    if not V&parts[0]:
        assert V==parts[1]
    elif not lift(9,len(V|parts[0])):
        assert V>=parts[1]

def C(T,Q=0,S=0,R=0,a=0,b=0,I=None):
    return 15*T+(3*T if I is None else I)+14*Q+2*S-2*R-30+2*a+b
def ub(T,B=0,S=0,I=0,Q=0):
    return (8*T-20+2*I+2*B-S+8*Q)//7

assert [C(0,S=6,a=3,b=6),C(0,Q=1,S=1,a=3,b=6),C(0,Q=2,a=3)]==[-6,-2,4]
assert C(1,Q=1,b=2)==4
assert C(1,S=5)==-2 and C(1,S=3,b=2)==-4
assert C(2,Q=1)==20 and 2*max(ok(10))==6<7
assert ub(3,Q=1,I=3)==2 and 6+2 < 4+6

assert max(ub(3,B=4,I=2),ub(3,I=6))==2
assert ub(3,B=2,I=2)==1
assert ub(3,B=3,S=1,I=0)==1
assert C(2,R=1,I=0)==-2 and C(2,I=0)==0
assert max(ub(2,B=3*b//2,I=2*(4-b)) for b in range(2,5))==1
assert ub(2,B=3,S=1,I=2)==0 and ub(2,B=4,I=0)==0

print("six-U face palettes:", [ok(d) for d in range(3,12)])
print("exact lift controls; all hold:", sum(len(js) for _,js,_ in A))
print("T<=3: zero survivors; T>=4: companion heavy-triangle bound")
