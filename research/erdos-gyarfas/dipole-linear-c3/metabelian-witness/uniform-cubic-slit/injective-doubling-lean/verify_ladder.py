"""Exact simple-cycle census for the one-bridge slit over C9, T=I,a=b=1."""
from collections import Counter, defaultdict
from math import comb
m=9
graph=defaultdict(set)
def add(u,v):
    graph[u].add(v)
    graph[v].add(u)
for x in range(m):
    for row in range(2):
        add((0,row,x),(1,row,x))
        add((0,row,x),(1,row,(x+1)%m))
    add((0,0,x),(1,1,x))
assert len(graph)==4*m and sum(map(len,graph.values()))==10*m
counts=Counter()
for root in sorted(graph):
    seen={root}
    def dfs(v):
        for nxt in graph[v]:
            if nxt==root and len(seen)>=3:
                counts[len(seen)]+=1
            elif root < nxt and nxt not in seen:
                seen.add(nxt)
                dfs(nxt)
                seen.remove(nxt)
    dfs(root)
assert all(v%2==0 for v in counts.values())
literal=Counter({k:v//2 for k,v in counts.items()})
structure=Counter()
for d in range(1,m):structure[4*d+2]+=m
for k in range(0,m,2):structure[2*m+k]+=2*comb(m,k)
assert literal==structure=={6:9,10:9,14:9,18:11,20:72,22:261,24:168,26:27,30:9,34:9}
assert not any(n&(n-1)==0 for n in literal)
print("Actual one-bridge C9 slit simple-cycle census:", sorted(literal.items()))
