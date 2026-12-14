from collections import defaultdict
def shore(b):
    G=defaultdict(set)
    def add(u,v):G[u].add(v);G[v].add(u)
    def cycle(P):
        for x,y in zip(P,P[1:]+P[:1]):add(x,y)
    cycle([11,10,12])
    cycle([12,*range(8)])
    x,y=10,b-1
    def paths(p):
        if p[-1]==y:
            yield len(p)-1
        else:
            for v in G[p[-1]]-set(p):yield from paths(p+[v])
    assert len(G)==11 and sum(map(len,G.values()))==24
    lengths=set(paths([x]))
    add(-1,x);add(-1,y)
    E={tuple(sorted((u,v))) for u in G for v in G[u]}
    cycles=set()
    def visit(p):
        for v in G[p[-1]]:
            if v==p[0]:
                if len(p)>2:cycles.add(frozenset(tuple(sorted((x,y))) for x,y in zip(p,p[1:]+p[:1])))
            elif v>p[0] and v not in p:visit(p+[v])
    for u in G:visit([u])
    assert E == set().union(*(c for c in cycles if len(c)-1 in (2,4,8,16)))
    for omit in G:
        Q=[min(set(G)-{omit})];S=set(Q)
        for x in Q:
            for y in G[x]-S-{omit}:
                S.add(y);Q.append(y)
        assert len(S)==len(G)-1
    return lengths,sorted({len(c) for c in cycles})
A,CA=shore(2);B,CB=shore(3)
assert A=={3,4,8,9} and B=={4,5,7,8}
assert CA==[3,5,6,9,10,11] and CB==[3,6,7,9,10]
powers={4,8,16,32}
assert not powers&(set(CA)|set(CB))
assert {x for x in A if x+1 in powers}=={3}
assert {x for x in B if x+1 in powers}=={7}
for P,Q in ((A,A),(A,B),(B,B)):
    for t in range(3):
        assert any(x+y+t in powers for x in P for y in Q)
print('Exact all-length spectrum, both cap-block connectivity tests, all-edge witnesses and 9 glue conditions: PASS')
