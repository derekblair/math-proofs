#!/usr/bin/env python3
from itertools import permutations, combinations, product
from collections import Counter
from functools import lru_cache
import sys,json
V=tuple(range(8)); PERM4=tuple(permutations(range(4))); pairs=tuple(combinations(range(4),2))
def rec(L):
    if not L:
        yield ();return
    x,*R=L
    for y in R:
        for t in rec([i for i in R if i!=y]):
            yield ((x,y),)+t
def perm_matchings():
    return sorted({tuple(sorted(tuple(sorted(p[i:i+2])) for i in range(0,8,2))) for p in permutations(V)})
def move(m,p):
    return tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in m))
def graph_rows(Ms):
    rows=[]
    for M in Ms:
        r=[None]*8
        for j,(a,b) in enumerate(M):r[a]=r[b]=j
        rows.append(r)
    return list(zip(*rows))
def projection(rows):
    out=[]
    for a,b in pairs:
        c=[0]*4
        for w in rows:c[w[b]]|=1<<w[a]
        out.append(tuple(c))
    return tuple(out)
@lru_cache(None)
def under_rows(c,p):
    return tuple(sum(((x>>j)&1)<<i for i,j in enumerate(p)) for x in c)
@lru_cache(None)
def leaf_options(c,p):
    x=under_rows(c,p)
    best=tuple(sorted(x))
    return best,tuple(q for q in PERM4 if tuple(x[i] for i in q)==best)
def canonical(g):
    # A permutation p has new index -> old index.
    # With p0 fixed, independently sort the columns of the first three masks.
    # Only ties can matter for the remaining three masks.
    best=None
    for p0 in PERM4:
        roots,opts=zip(*(leaf_options(g[i],p0) for i in range(3)))
        if best is not None and roots>best[:3]:continue
        for p1,p2,p3 in product(*opts):
            r=(p1,p1,p2);q=(p2,p3,p3)
            tail=[]
            for i in range(3):
                cols=under_rows(g[3+i],r[i])
                tail.append(tuple(cols[c] for c in q[i]))
            c=roots+tuple(tail)
            if best is None or c<best:best=c
    return best
def validate(g):
    return len(g)==6 and all(len(x)==4 and all(0<=c<16 and c.bit_count()==2 for c in x) and all(sum((c>>i)&1 for c in x)==2 for i in range(4)) for x in g)
def exact(g):
    # Independent literal exact cover of the 48 residual pairs.
    assert validate(g)
    Z=[];d={}
    for k,c in enumerate(g):
        for j,x in enumerate(c):
            for i in range(4):
                if x>>i&1:d[k,i,j]=len(d)
    assert len(d)==48
    for w in product(range(4),repeat=4):
        a=[(k,w[i],w[j]) for k,(i,j) in enumerate(pairs)]
        if all(x in d for x in a):Z.append(sum(1<<d[x] for x in a))
    incidence=[[] for k in d]
    for t in Z:
        for i in range(48):
            if t>>i&1:incidence[i].append(t)
    @lru_cache(None)
    def search(mask):
        if not mask:return 1
        options=min(([t for t in incidence[i] if t&mask==t] for i in range(48) if mask>>i&1),key=len)
        return sum(search(mask^t) for t in options)
    return search((1<<48)-1)
def enumerate_orbits(mode):
    M=list(rec(V)) if mode=='recursive' else perm_matchings()
    E=list(map(set,M)); I={m:i for i,m in enumerate(M)}
    assert len(I)==105
    G=[{j for j,s in enumerate(E) if not s&t} for t in E]
    F={tuple(s) for i in G[0] for j in G[0]&G[i] for k in G[0]&G[i]&G[j] for s in [(i,j,k)]}
    assert len(F)==27456
    if mode=='recursive':
        PS=[p for p in permutations(V) if move(M[0],p)==M[0]]
    else:
        # Construct the stabilizer independently: permute the four edges and flip endpoints.
        PS=[tuple(2*j+((x>>k&1)^e) for k,j in enumerate(p) for e in range(2)) for p in PERM4 for x in range(16)]
    A=[tuple(I[move(m,p)] for m in M) for p in PS]
    assert len(set(A))==384 and all(a[0]==0 for a in A)
    if mode=='recursive':
        O=[]
        while F:
            x=min(F); orb={tuple(a[i] for i in x) for a in A}; assert orb<=F
            F-=orb;O.append(x)
    else:
        # Independently canonize the entire candidate set instead of deleting orbits.
        O=sorted({min(tuple(a[i] for i in x) for a in A) for x in F})
    assert len(O)==152
    return M,O
def catalogue(mode):
    M,O=enumerate_orbits(mode)
    C=Counter()
    for t in O:
        W=graph_rows([M[0],*(M[i] for i in t)])
        R=projection(W)
        assert validate(R)
        c=canonical(R);assert canonical(c)==c
        C[c]+=1
    return C
def c8(cols):
    return len(set(cols))==4
def coarse(g):
    return tuple(c8(x) for x in g)
if __name__=='__main__':
    mode=sys.argv[1]
    C=catalogue(mode)
    print('CATALOGUE',len(C),sum(C.values()),sum(1 for z in C if exact(z)),Counter(exact(z) for z in C))
    for c in sorted(C):print(json.dumps({'columns':c,'familyOrbits':C[c],'literalCompletions':exact(c)},separators=(',',':')))
    # Generate a deterministic incompatible literal example, with coarse profile allowed.
    for c in sorted(C):
        found=False
        for i in range(6):
            for p in PERM4:
                d=c[:i]+(tuple(c[i][x] for x in p),)+c[i+1:]
                if d!=c and canonical(d) not in C:
                    assert coarse(d)==coarse(c) and exact(d)==0
                    print('NEGATIVE',json.dumps({'columns':d,'coarse':coarse(d),'pointwiseCompatibleColumns':c},separators=(',',':')))
                    found=True;break
            if found:break
        if found:break
    assert found
