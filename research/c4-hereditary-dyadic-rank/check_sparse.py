from itertools import combinations
from random import Random
from dyadic import count,chart

def literal(n,E):
    adj=[set() for _ in range(n)]
    for i,j in E:adj[i].add(j);adj[j].add(i)
    return sum((len(c:=(adj[i]&adj[j]))*(len(c)-1))//2 for i,j in combinations(range(n),2))//2

r=Random(734691)
for n in range(6):
    P=list(combinations(range(n),2))
    for m in range(1<<len(P)):
        E=[e for i,e in enumerate(P) if m>>i&1]
        assert count(n,E)==literal(n,E)
for n in [6,7,8,9,10,11,12,15,16,17,19,23,27,32,40,48,64,80]:
    P=list(combinations(range(n),2))
    for _ in range(25):
        p=r.random()
        E=[e for e in P if r.random()<p]
        assert count(n,E)==literal(n,E)
# A 16-by-16 identity block has rank 16: rank cap triggers adaptively.
assert chart([{i} for i in range(16)],16,32**2) is None
print('PASS 1100 labeled graphs through order five, 450 larger random cases, and rank cap')
