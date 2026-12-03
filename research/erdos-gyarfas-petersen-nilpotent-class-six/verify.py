"""Exact replay in the free class-two group on the two long-arm gains."""
from itertools import combinations
from math import gcd
arms=((0,2,1),(0,3,4,1),(0,5,6,1))
edges={}
for a,g in zip(arms,((0,0),(1,0),(0,1))):
    for i,(v,w) in enumerate(zip(a,a[1:])):
        h=g if i==0 else (0,0)
        edges[v,w]=h
        edges[w,v]=tuple(-x for x in h)

def walk(word,start):
    v,x,y,z=start
    assert word[0]==v
    A=[start]
    for w in word[1:]:
        a,b=edges[v,w]
        v,x,y,z=w,x+a,y+b,z+x*b
        A.append((v,x,y,z))
    return A

loop=(0,2,1,4,3,0,2,1,6,5,0,3,4,1,2,0,5,6,1,4,3,0,5,6,1,2,0,3,4,1,6,5,0)
bridge=(0,5,6,1,2,0,3,4,1,6,5,0,2,1,4,3,0,2,1,4,3,0,5,6,1,4,3,0,2,1,6,5,0)
U=walk(loop,(0,0,0,0))
V=walk(loop,(0,-2,0,0))
W=walk(bridge,(0,-1,0,0))
assert all(len(P)==33 for P in (U,V,W))
assert U[0]==U[-1] and V[0]==V[-1]
assert W[0] in U[:-1] and W[-1] in V[:-1]
T=U[:-1]+V[:-1]+W[1:-1]
assert len(set(T))==len(T)==95
g,z=set(),set()
for (a,x,y,h),(b,u,v,k) in combinations(T,2):
    if a!=b:
        continue
    if (x,y)!=(u,v):
        g.add(gcd(x-u,y-v))
    else:
        z.add(abs(h-k))
assert g=={1,2,3} and z=={1,2}
print('95 distinct vertices; phase obstructions', sorted(g), sorted(z))
