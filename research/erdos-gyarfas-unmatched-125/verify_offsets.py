from itertools import combinations
from windows import dy
def profile(edges, attach):
    n=1+max(max(v) for v in edges)
    a=[{} for _ in range(n+4)]
    def add(u,v,m):
      a[u][v]=m;a[v][u]=m
    for u,v in edges:add(u,v,(0,1))
    for i,j in enumerate(attach):add(j,n+i,(0,1))
    add(n,n+1,(1,0));add(n+2,n+3,(2,0))
    res=[set() for _ in range(4)]
    def dfs(s,route,mask,size):
        u=route[-1]
        if len(route)>2 and s in a[u] and route[1]<u:
            tag,w=a[u][s]
            res[mask|tag].add(size+w)
        for v,(tag,w) in a[u].items():
            if v>s and v not in route:dfs(s,route+[v],mask|tag,size+w)
    for s in range(len(a)):dfs(s,[s],0,0)
    return tuple(tuple(sorted(t)) for t in res)
cases=[
("01",(0,1,0,1),((),(3,),(3,),(4,))),
("01 04 12 13 23",(2,4,3,4),((3,),(5,6),(5,6),(5,6))),
("01 04 12 13 23",(0,4,2,4),((3,),(3,),(5,6),(6,7))),
]
for e,a,w in cases:
    E=[tuple(map(int,s)) for s in e.split()]
    assert profile(E,a)==w
print('Inherited unmatched repair offset table exact')
A=[4,6,15]; B=[12,14,16]
def mask(M):return {k for k in range(3,28) if not any(dy(k+j) for j in (3,5,6,8)) and not any(dy(k+m+j) for m in M for j in (6,8,9))}
X=mask(B);Y=mask(A)
assert X=={4,6,15,16,17,18,19,20,21,22,23,25}
assert Y=={7,12,14,15,16,21,23,25}
assert {(x,y) for x in X for y in Y if dy(x+y+7)}=={(4,21),(18,7)}
print('Non-Hamiltonian length disjunction exact')
# a,b,c,u,v,w,z numbered 0--6; the tagged order is (p,s,q,r).
S=[tuple(map(int,s)) for s in '03 04 15 16 35 46 02 12'.split()]
R=profile(S,(3,6,4,5))
assert R[1:] == ((5,6,8),(5,6,8),(6,8,9)),R
assert all(not dy(k) for k in R[0]),R
print('Old unmatched one- and two-excursion cycle offsets exact')
