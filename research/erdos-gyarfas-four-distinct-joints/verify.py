"""Exact finite witness replay for the joint profiles."""
from itertools import combinations
from collections import defaultdict
edges = ["ca", "cb", "ax", "aX", "by", "bY", "xy", "XY", "xp", "Xq", "yr", "Ys"]

def paths(edges, start, finish):
    adj = defaultdict(set)
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    def visit(p):
        u = p[-1]
        if u == finish:
            yield p
        else:
            for v in adj[u] - set(p):
                yield from visit(p + v)
    return list(visit(start))

expected = [{4,6,7}, {3,6,7}, {3,5,6,8}]
same = {"pq", "rs"}
matched = {"pr", "qs"}
term = [e for e in edges if "c" not in e]
for u, v in combinations("pqrs", 2):
    direct = {len(p)-1 for p in paths(edges, u, v)}
    via_terminal = {
        len(p)+len(k)-3
        for x,y in ((u,v),(v,u))
        for p in paths(term, "a", x) for k in paths(term, y, "b")
        if set(p).isdisjoint(k)
    }
    pair = u+v
    case = 0 if pair in same else 1 if pair in matched else 2
    offsets=direct|via_terminal
    assert offsets==expected[case], (pair, direct, via_terminal)
    assert all(any((Q+t) in (4,8,16) for t in offsets) for Q in (1,2))
    if case==2:
        assert any(3+t in (4,8,16) for t in offsets)
    if case==0:
        assert any(4+t in (4,8,16) for t in offsets)
witness="caXYzxybc"
unmatched=[e for e in edges if "p" not in e and "s" not in e]+["xz","Yz"]
assert len(witness)==9 and len(set(witness[:-1]))==8
assert all((u+v in unmatched) or (v+u in unmatched) for u,v in zip(witness,witness[1:]))
print("PASS: six exact joint offset masks and original unmatched-sharing C8")
