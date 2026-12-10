from itertools import product
from collections import Counter
nl,nr=3,4
n=nl+nr
ambient=list(product(range(nl),range(nl,n)))
counts=Counter()

def cycles(rows):
    def dfs(root, p, seen, cur):
        for w in rows[cur]:
            if w==root and len(p)>=3 and p[1]<p[-1]:
                yield p
            elif w>root and w not in seen:
                yield from dfs(root,p+[w],seen|{w},w)
    for root in range(len(rows)):
        yield from dfs(root,[root],{root},root)

for mask in range(1<<len(ambient)):
    rows=[set() for _ in range(n)]
    for i,(a,b) in enumerate(ambient):
        if mask>>i&1:
            rows[a].add(b);rows[b].add(a)
    for p in range(1,1<<n):
        ps={i for i in range(n) if p>>i&1}
        if len(ps)<2 or any(len(row & ps)>1 for row in rows):
            continue
        ns=set(range(n))-ps
        vs=list(sorted(ns))
        lift={j:i for i,j in enumerate(vs)}
        q=len(ns); new=[set() for _ in range(q+1)]
        for v in ns:
            for w in rows[v]:
                new[lift[v]].add(q if w in ps else lift[w])
        for v in ns:
            if q in new[lift[v]]:new[q].add(lift[v])
        counts['controls']+=1
        assert all(len(new[lift[v]])==len(rows[v]) for v in ns)
        e=sum(len(rows[v]&ps) for v in ps)//2
        assert len(new[q])==sum(len(rows[v]) for v in ps)-2*e
        if min(len(rows[v]) for v in ps)>=2:
            assert len(new[q])>=len(ps)
            counts['eligible_port_degrees']+=1
        for path in cycles(new):
            if len(path)%2:continue
            counts['even quotient cycles']+=1
            if q not in path:continue
            j=path.index(q); k=path[j+1:]+path[:j]
            k=[vs[t] for t in k]
            a,=rows[k[0]]&ps
            b,=rows[k[-1]]&ps
            assert all(v not in ps for v in k)
            if a==b:
                counts['same port lifts']+=1
                assert len({a,*k})==len(path)
            else:
                counts['distinct port paths']+=1
                assert (a<nl)==(b<nl)
                assert len({a,b,*k})==len(path)+1
            assert all(v in rows[u] for u,v in zip([a,*k],[*k,b]))
print(dict(counts))
