from itertools import combinations,product
def graph(fibers, signatures, extras=()):
    G=[set() for i in range(sum(fibers))]
    base=[sum(fibers[:i]) for i in range(len(fibers))]
    def edge(i,j):G[i].add(j);G[j].add(i)
    for (a,b), t in signatures.items():
        for u in range(2):edge(base[a]+u,base[b]+(u^t))
    for a,b,u,v in extras:edge(base[a]+u,base[b]+v)
    return G
def free(G):
    return all(len(G[i]&G[j])<=1 for i,j in combinations(range(len(G)),2))
r12=0
for signs in product(range(2),repeat=3):
    D=dict(zip(combinations(range(3),2),signs))
    for endpoints in product(range(2),repeat=3):
        assert not free(graph((2,2,2,1),D,[(i,3,u,0) for i,u in enumerate(endpoints)]))
        r12+=1
r13=0
for absent in combinations(range(4),2):
    full=[p for p in combinations(range(4),2) if p!=absent]
    for signs in product(range(2),repeat=5):
        D=dict(zip(full,signs))
        for u,v in product(range(2),repeat=2):
            assert not free(graph((2,2,2,2),D,[(*absent,u,v)]))
            r13+=1
def f(a,b):
    c=0
    while b:
        if b&1:c^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return c
D=[(1,0),(0,1),(1,1),(1,2)]
S=[(1,2),(1,2),(1,3),(2,3)]
P=[(f(s,x),f(s,y)) for (x,y),O in zip(D,S) for s in O]
G=[{j for j,(c,d) in enumerate(P) if f(a,d)^f(b,c)==1} for a,b in P]
assert free(G)
assert sum(map(len,G))==20
print('r12 forbidden lifts',r12,'r13 forbidden lifts',r13,'GF4 witness',P,'core edges',sum(map(len,G))//2)
