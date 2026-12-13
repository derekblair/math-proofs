from itertools import product, combinations
from collections import Counter
nl,nr=3,4
n=nl+nr
ambient=list(product(range(nl),range(nl,n)))
counts=Counter()

def cycles(rows, root):
    def dfs(p, seen, x):
        for y in rows[x]:
            if y==root and len(p)>=3 and p[1]<p[-1]:
                yield p
            elif y not in seen:
                yield from dfs(p+[y],seen|{y},y)
    yield from dfs([root],{root},root)

for mask in range(1<<len(ambient)):
    rows=[set() for _ in range(n)]
    for i,(a,b) in enumerate(ambient):
        if mask>>i&1:
            rows[a].add(b);rows[b].add(a)
    for side,opp in ((list(range(nl)),list(range(nl,n))),(list(range(nl,n)),list(range(nl)))):
        for z in range(2,len(side)+1):
            for pp in combinations(side,z):
                ps=set(pp)
                if any(len(row&ps)>1 for row in rows) or min(len(rows[v]) for v in ps)<2:continue
                ns=set(range(n))-ps
                q=n; new=[set() for _ in range(n+1)]
                for v in ns:new[v]={q if w in ps else w for w in rows[v]}
                for v in ns:
                    if q in new[v]:new[q].add(v)
                assert len(new[q])==sum(len(rows[v]) for v in ps)>=4
                assert all(len(new[v])==len(rows[v]) for v in ns)
                base=list(cycles(new,q))
                for ndef in range(3):
                    for d in combinations(opp,ndef):
                        if any(len(rows[v])!=2 for v in d):continue
                        edge=None
                        if len(d)==1:
                            edge=d[0],next(v for v in opp if v not in d)
                        if len(d)==2:
                            edge=d
                        if edge:
                            a,b=edge
                            assert b not in new[a]
                            new[a].add(b);new[b].add(a)
                        assert all(len(new[v])>=3 for v in d)
                        after=list(cycles(new,q))
                        assert sorted(p for p in base if len(p)%2==0)==sorted(p for p in after if len(p)%2==0)
                        if edge:
                            new[a].remove(b);new[b].remove(a)
                        counts[('repairs',ndef)]+=1
                        for p in after:
                            if len(p)%2:continue
                            a,=rows[p[1]]&ps
                            b,=rows[p[-1]]&ps
                            assert all(v not in ps for v in p[1:])
                            if a!=b:counts['even paths']+=1
                            else:counts['even cycles']+=1
                            assert all(v in rows[u] for u,v in zip([a]+p[1:],p[1:]+[b]))
print(dict(counts))
