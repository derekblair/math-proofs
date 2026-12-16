from itertools import accumulate
from pathlib import Path
from random import Random
import json
lines=Path('AUDIT18.log').read_text().splitlines()
X=[tuple(map(int,l.split())) for l in lines]
assert len(X)==64 and [q[0] for q in X]==list(range(1,65))
assert tuple(sum(q[i] for q in X) for i in range(1,5))==(146406,432,148,0)
O=list(range(64));Random(315887).shuffle(O)
for f,start,end in [('FAST18.log',0,34),('FAST18-TAIL.log',34,64)]:
    Y=[l.split() for l in Path(f).read_text().splitlines()]
    assert [int(l[1]) for l in Y]==list(range(start+1,end+1))
    assert [int(l[-1]) for l in Y]==list(accumulate(X[i][3] for i in O[start:end]))
print('All 64 individual class counts agree; four-layer layouts 148; five-layer layouts 0')
n=18;C=json.load(open('witness-four.json'));G=[set()for _ in range(4*n)]
assert len(C)==3
for i,E in enumerate(C):
    assert len(E)==2*n and len(set(map(tuple,E)))==2*n
    assert all(0<=a<n and 0<=b<n for a,b in E)
    assert all(sum(a==q for a,b in E)==2 and sum(b==q for a,b in E)==2 for q in range(n))
    for a,b in E:
        x=i*n+a;y=(i+1)*n+b;G[x].add(y);G[y].add(x)
for L in (4,8):
    for r in range(len(G)):
        def dfs(u,k,S):
            if k==L-1:return r in G[u]
            return any(v>r and not S>>v&1 and dfs(v,k+1,S|1<<v) for v in G[u])
        assert not dfs(r,0,1<<r)
print('Actual four-layer literal graph: regular interfaces, no C4/C8')
