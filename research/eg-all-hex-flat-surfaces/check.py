#!/usr/bin/env python3
from itertools import combinations, product

def hits(d,m):
    return any(d+m<=target<=d+2*m for target in (8,16))
pal = [i for i in range(7) if not hits(6,i)]
assert pal == [0,3,4]
for i,j in product(pal, repeat=2):
    allowed = [a for a in range(3)
               if a<=min(i,j) and 2-a<=min(6-i,6-j)
               and not hits(10,i+j-a)]
    if i == 0 and j: assert allowed == []
    if i == 3: assert all(a == 0 for a in allowed)
    if i == 4: assert 2 not in allowed
for m in (3,4):
    for w in combinations(range(6),m):
        e = [int(i in w)+int((i+1)%6 in w) for i in range(6)]
        assert sum(a>=1 for a in e)>=4 if m==3 else e.count(2)>=2
keys = ['03','13','14','24','02']
pairs = [('02','13'),('13','24'),('03','14')]
def alternate(s,t):
    a,b=map(int,s); c,d=map(int,t)
    return (a<c<b<d) or (c<a<d<b)
assert all(alternate(s,t) for s,t in pairs)
surviving = 0
for nums in product((0,1), repeat=len(keys)):
    x = dict(zip(keys,nums))
    clauses = [('03','13'),('14','24'),('02','03'),('13','14')]
    if all(x[s] or x[t] for s,t in clauses):
        surviving += 1
        assert any(x[s] and x[t] for s,t in pairs)
assert 2*(6-1) + 18 + 5*6 == 58
assert 7+(7+2)==16 and 2*7+(8+2)==24
assert 9*(7-6)-(7+2)==0 and 9-1==8
print(f"Exact hexagon palettes, {surviving} link-clause assignments and linear constants passed")
