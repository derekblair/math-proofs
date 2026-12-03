"""Replay one balanced 16--16--16 barbell over Z² and certify all p>=5."""
from itertools import combinations
from math import gcd

arms=((0,2,1),(0,3,4,1),(0,5,6,1))
edges={}
for a,g in zip(arms,((0,0),(1,0),(0,1))):
    for i,(v,w) in enumerate(zip(a,a[1:])):
        h=g if i==0 else (0,0)
        edges[v,w]=h
        edges[w,v]=tuple(-x for x in h)

def walk(word,base):
    assert word[0]==base[0]
    W=[base]
    for u,v in zip(word,word[1:]):
        x,y=edges[u,v]
        _,s,t=W[-1]
        W.append((v,s+x,t+y))
    return W

cycle=[0]
for i,j in enumerate((0,1,2,0,1,2)):
    cycle.extend(arms[j][::1 if i%2==0 else -1][1:])
bridge=(0,2,1,4,3,0,2,1,4,3,0,5,6,1,4,3,0)

C=walk(cycle,(0,0,0))
D=walk(cycle,(0,-4,1))
P=walk(bridge,(0,-1,0))
assert all(len(w)==17 for w in (C,D,P))
assert C[0]==C[-1] and D[0]==D[-1]  # raw integral winding, not just finite closure
assert P[0] in C[:-1] and P[-1] in D[:-1]
S=C[:-1]+D[:-1]+P[1:-1]
assert len(S)==47 and len(set(S))==47
assert {gcd(abs(x-u),abs(y-v)) for (a,x,y),(b,u,v) in combinations(S,2) if a==b}=={1,2,3,4}
print('balanced 16+16+2*16 barbell verified over Z^2 and every F_p, p >= 5')
