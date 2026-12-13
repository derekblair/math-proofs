from itertools import product, combinations, permutations
from collections import Counter
nl,nr=3,4
n=nl+nr
ambient=list(product(range(nl),range(nl,n)))
counts=Counter()

def paths(rows, s, b, banned):
    def dfs(p, seen, u):
        if u==b:
            yield len(p)-1
            return
        for v in rows[u]-seen:
            yield from dfs(p+[v],seen|{v},v)
    return dfs([s],{s,*banned},s)

for mask in range(1<<len(ambient)):
    rows=[set() for _ in range(n)]
    for i,(a,b) in enumerate(ambient):
        if mask>>i&1:
            rows[a].add(b);rows[b].add(a)
    for left,right in ((range(nl),range(nl,n)),(range(nl,n),range(nl))):
        for (s,t),c in product(permutations(left,2),right):
            if c in rows[s] or any(len(rows[v])!=2 for v in (s,t,c)):
                continue
            if any(len(row & {s,t,c})>1 for row in rows):
                continue
            q=n
            new=[set() for _ in range(q+1)]
            for a in range(n):
                for b in rows[a]:
                    x=q if a in (t,c) else a
                    y=q if b in (t,c) else b
                    if x!=y:new[x].add(y)
            assert q not in new[s]
            assert len(new[q])>=2
            assert all(len(new[v])==len(rows[v]) for v in range(n) if v not in (t,c))
            new[s].add(q);new[q].add(s)
            assert len(new[s])>=3 and len(new[q])>=3
            # A quotient cycle using the new edge is exactly an old
            # quotient s--q path of length >=2, closed by that edge.
            new[s].remove(q);new[q].remove(s)
            a=Counter(l+1 for l in paths(new,s,q,[]) if (l+1)%2==0)
            b=Counter(l+1 for l in paths(rows,s,c,[t]))
            assert a==b
            counts['valid repairs']+=1
            counts['internal edge cases']+=t in rows[c]
            counts['new even cycle appearances']+=sum(a.values())
print(dict(counts))

# Two explicit higher-size controls with no edge t--c. Include
# a dyadic-minus-one path (length seven), and another arm in a
# disjoint component of the test so both quotient lifts stay visible.
# Colors are the declared left/right sets, not integer parities.
s,t,c=0,1,7
left=set(range(7))
def planted(edges, expected):
    rows=[set() for _ in range(14)]
    for u,v in edges:
        assert (u in left)!=(v in left)
        rows[u].add(v);rows[v].add(u)
    assert all(len(rows[v])==2 for v in (s,t,c))
    assert all(len(row&{s,t,c})<=1 for row in rows)
    assert c not in rows[s] and c not in rows[t]
    q=14
    new=[set() for _ in range(q+1)]
    for a in range(q):
        for b in rows[a]:
            x=q if a in (t,c) else a
            y=q if b in (t,c) else b
            if x!=y:new[x].add(y)
    assert q not in new[s] and len(new[q])==4
    direct=Counter(l+1 for l in paths(rows,s,c,[t]))
    quot=Counter(l+1 for l in paths(new,s,q,[]) if (l+1)%2==0)
    assert direct==quot==Counter({expected:1})
planted([(0,8),(0,9),(1,10),(1,11),(2,7),(3,7),(2,8)],4)
planted([(0,8),(0,9),(1,10),(1,11),(2,7),(3,7),(4,8),(4,12),(5,12),(5,13),(2,13)],8)
print("Explicit nonadjacent t-c controls: 2; exact new even lengths 4 and 8")
