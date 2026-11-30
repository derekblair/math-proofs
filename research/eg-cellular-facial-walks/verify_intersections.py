from itertools import combinations,product
from collections import Counter

def make(p,q,crossed):
    paths=[(0,1,1),(2,3,1),(0,2,p[0]),(1,3,p[1])]
    pair=[(0,3),(1,2)] if crossed else [(0,2),(1,3)]
    paths += [(u,v,w) for (u,v),w in zip(pair,q)]
    E=set(); N=4
    for u,v,d in paths:
        path=[u]+list(range(N,N+d-1))+[v];N+=d-1
        for x,y in zip(path,path[1:]):
            e=tuple(sorted((x,y)))
            if e in E:return None
            E.add(e)
    return N,E

def lengths(N,E):
    g=[set() for _ in range(N)]
    for u,v in E:g[u].add(v);g[v].add(u)
    out=set()
    def dfs(r,v,seen):
        for w in g[v]:
            if w==r and len(seen)>=3:out.add(len(seen))
            elif w>r and w not in seen:dfs(r,w,seen|{w})
    for r in range(N):dfs(r,r,{r})
    return out
rows=Counter()
for a,b in product((5,6),repeat=2):
    for i,j in product(range(1,a-2),range(1,b-2)):
        for c in (False,True):
            H=make((i,a-2-i),(j,b-2-j),c)
            if H is None:continue
            s=lengths(*H)
            assert s.intersection({3,4,8}),(a,b,i,j,c,s)
            rows[(a,b,c)]+=1
print("two shared edges:", sum(rows.values()), sorted(rows.items()))
n=0
for E in combinations(combinations(range(6),2),9):
    if any(sum(v in e for e in E)!=3 for v in range(6)):continue
    assert 4 in lengths(6,E);n+=1
assert n==70
print("three shared edges:",n,"labelled cubic graphs of order six")
