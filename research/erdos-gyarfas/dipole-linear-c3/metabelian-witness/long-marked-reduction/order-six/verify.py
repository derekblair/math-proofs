from itertools import combinations, product
from math import gcd

W = ('0101012010201212', '0101012010210212', '0101012101201202', '0101012101210202')
ROOT = (0, 0, 0)
def step(v, c):
    shore, lane, level = v
    d = 1-2*shore
    return (1-shore, lane^(c == '1'), level+d*(c == '2'))

def trace(w):
    p = [ROOT]
    for c in w:
        p.append(step(p[-1], c))
    return p

for long in ('2012', '2102'):
    P = [trace(w) for w in ('10', '01', long)]
    assert all(p[-1] == (0, 1, 0) and len(set(p)) == len(p) for p in P)
    assert all(not set(p[1:-1]) & set(q[1:-1]) for p, q in combinations(P, 2))

def rows(bits):
    w = W[2*bits[1]+bits[2]]; p = trace(w); e = 0; q = []
    assert p[0] == p[-1] and all(0 <= v[2] <= 2 for v in p)
    for (s,i,j),c in zip(p,w):
        q.append(e)
        if c == '1':
            out = bits[j] if i == s else bits[j]-1
            e += (1-2*s)*out
    assert e == 0
    assert {abs(q[i]-q[j]) for i,j in combinations(range(16),2) if p[i] == p[j]} == {1}
    return list(zip(p,q))

for b,c in product(range(2),repeat=2):
    rows((0,b,c))

def raw_edges(F,A,B,Y):
    V = list(product(range(2),range(2),range(3),F)); E = {v:set() for v in V}
    def edge(v,w):
        E[v].add(w); E[w].add(v)
    for v in V:
        s,i,j,z = v
        if s: continue
        edge(v,(1,i,j,z))
        edge(v,(1,1-i,j,A[j][z] if i==0 else B[j].index(z)))
        edge(v,(1,i,(j+1)%3,z if j<2 else Y[i][z]))
    assert all(len(a)==3 for a in E.values())
    return E

def has_walk(E,start,walk):
    return walk[0] == walk[-1] == start and len(set(walk[:-1])) == len(walk)-1 and all(b in E[a] for a,b in zip(walk,walk[1:]))

N = 0
for m in range(2,20):
    I = tuple(range(m))
    for d in range(1,m):
        for b,c in product(range(2),repeat=2):
            bits = (0,b,c)
            A = tuple(tuple((x+i*d)%m for x in I) for i in bits)
            B = tuple(tuple((x+(1-i)*d)%m for x in I) for i in bits)
            E = raw_edges(I,A,B,(I,I))
            for x in I:
                walk = [(*v,(x+e*d)%m) for v,e in rows(bits)]+[(*ROOT,x)]
                assert has_walk(E,(*ROOT,x),walk); N += 1
# Check the fixed-gap proof's nontranslation no-shift branch for arbitrary
# affine permutations with some fixed and some nonfixed points, too.
for m in range(2,20):
    I=tuple(range(m))
    for a,b in product(I,repeat=2):
        if gcd(a,m)!=1: continue
        G=tuple((a*x+b)%m for x in I)
        G2=tuple(G[G[x]] for x in I)
        E=raw_edges(I,(I,)*3,(G,)*3,(I,I))
        for x in I:
            if G[x]==x: continue
            walk=[(*v,(x,G[x],G2[x])[e]) for v,e in rows((0,0,0))]+[(*ROOT,x)]
            assert has_walk(E,(*ROOT,x),walk); N += 1
print(f'PASS: two exact theta geometries, four integer C16 tapes, {N} literal finite graph lifts')
