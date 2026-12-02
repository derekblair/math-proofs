"""Exact scaffold paths and bipartite parity masks for the two replacements."""
from itertools import combinations
from collections import defaultdict

mask = dict(zip(("pq","pr","ps","qr","qs","rs"), (
    {4,6,7}, {3,6,7}, {3,5,6,8}, {3,5,6,8}, {3,6,7}, {4,6,7},
)))
checks = (
    ("uw wv pw qu ru sv", (0,0,1,1), (3,3,3,2,4,4), 5),
    ("qw wv pw rq sv", (0,1,1,1), (2,3,3,1,3,4), 4),
)
ports = "pqrs"
for data, bits, expected, both in checks:
    edges=data.split()
    adj=defaultdict(set)
    for u,v in edges:
        adj[u].add(v); adj[v].add(u)
    assert len(edges)==len(adj)-1
    assert len(adj['v'])==2 and len(adj['w'])==3
    assert all(len(adj[p])>=1 for p in ports)
    assert ('u' not in adj or len(adj['u'])==3)
    color=dict(zip(ports,bits))
    def simple(start, finish):
        def visit(path):
            if path[-1] == finish:
                yield path
            else:
                for v in adj[path[-1]]-set(path):
                    yield from visit(path+v)
        return list(visit(start))
    paths={}
    for (p,q),want in zip(combinations(ports,2),expected):
        got=simple(p,q)
        assert len(got)==1 and len(got[0])-1==want
        paths[p+q]=got[0]
        if (color[p]+color[q]+want)%2==0:
            assert want in mask[p+q]
    pairs=[]
    for a,b,c,d in ("pqrs","prqs","psqr"):
        P,Q=paths[a+b],paths[c+d]
        if set(P).isdisjoint(Q):
            pairs.append((a+b,c+d,len(P)+len(Q)-2))
            assert (len(P)+len(Q)-2+sum(bits))%2==1
    assert pairs==[("ps","qr",both)]
print("PASS: exact tree replacement paths, one-excursion old masks and disjoint-pair parity")
