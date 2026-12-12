"""Exact weighted URM multicolored-clique replay, wholly integer/std library."""
from itertools import combinations,product
from functools import lru_cache
from collections import Counter
from random import Random

def structure(sizes, E):
    k=len(sizes);pairs=tuple(combinations(range(k),2))
    types=tuple((i,i) for i in range(k))+pairs
    X=tuple((s,a) for s in types for a in range(sizes[s[0]]))
    Y=tuple((s,b) for s in types for b in range(sizes[s[1]]))
    def graph(x,y):
        (i,j),a=x; (p,q),b=y
        if (i,j)==(p,q):return True
        if i==j and p<q:
            if i==p:return True
            if i==q:return a!=b
        if i<j and p==q:
            if j==p:return True
            if i==p:return a!=b
        return False
    def positive(x,y):
        (i,j),a=x; (p,q),b=y
        return (i,j)==(p,q) and (a==b if i==j else (a,b) in E[i,j])
    G=frozenset((i,j) for i,x in enumerate(X) for j,y in enumerate(Y) if graph(x,y))
    P=frozenset((i,j) for i,x in enumerate(X) for j,y in enumerate(Y) if positive(x,y))
    assert P<=G
    return types,X,Y,G,P

def match_count(G,L,R,cap=2):
    L=tuple(sorted(L));R=tuple(sorted(R))
    A=[sum(1<<j for j,y in enumerate(R) if (x,y) in G) for x in L]
    @lru_cache(None)
    def run(S):
        i=len(L)-S.bit_count()
        if i==len(L):return 1
        T=S&A[i];q=0
        while T and q<cap:
            x=T&-T;T^=x;q+=run(S^x)
        return min(cap,q)
    return run((1<<len(R))-1)

def unique(G,M):
    L={x for x,y in M};R={y for x,y in M}
    assert len(L)==len(R)==len(M) and set(M)<=G
    return match_count(G,L,R)==1

def all_matchings(G, N):
    adj=[tuple(y for a,y in sorted(G) if a==x) for x in range(N)]
    def walk(x,mask,cur):
        if x==N:yield tuple(cur);return
        yield from walk(x+1,mask,cur)
        for y in adj[x]:
            if mask>>y&1:continue
            cur.append((x,y));yield from walk(x+1,mask|(1<<y),cur);cur.pop()
    return walk(0,0,[])

def cliques(sizes,E):
    return [xs for xs in product(*(range(s) for s in sizes))
            if all((xs[i],xs[j]) in E[i,j] for i,j in E)]

def maxscore(G,M,P,zero_weight):
    return sum(1 if e in P else (0 if zero_weight else -1) for e in M)

def all_inputs(sizes):
    pairs=tuple(combinations(range(len(sizes)),2))
    seeds=[(ij,x,y) for ij in pairs for x,y in product(range(sizes[ij[0]]),range(sizes[ij[1]]))]
    for B in product((False,True),repeat=len(seeds)):
        E={p:set() for p in pairs}
        for (p,x,y),on in zip(seeds,B):
            if on:E[p].add((x,y))
        yield E

def high(sizes,E):
    types,X,Y,G,P=structure(sizes,E)
    bags=[tuple((a,b) for a,b in P if X[a][0]==s) for s in types]
    cnt=bad=zero_extensions=0
    for M in product(*bags):
        expected=all(X[a][1]==X[c][1] and Y[b][1]==X[d][1]
                     for (a,b),s in zip(M,types) if s[0]!=s[1]
                     for c,d in [(M[s[0]][0],M[s[1]][0])])
        got=unique(G,M)
        assert got==expected,(sizes,E,M)
        # All local mismatches have an actual alternating 4-cycle.
        if not expected:
            assert any((a,d) in G and (c,b) in G
                       for (a,b),(c,d) in combinations(M,2))
            bad+=1
            continue
        cnt+=1
        L={a for a,b in M};R={b for a,b in M}
        for e in G-P:
            if e[0] in L or e[1] in R:continue
            assert not unique(G,M+(e,)),(sizes,E,M,e)
            assert any((a,e[1]) in G and (e[0],b) in G for a,b in M),(sizes,E,M,e)
            zero_extensions+=1
    assert cnt==len(cliques(sizes,E))
    return cnt,bad,zero_extensions

if __name__=='__main__':
    full=0;match=0;qualified=0
    for sizes in ((1,1),(1,2),(2,2),(2,3),(1,1,1),(1,1,2)):
        E0=next(all_inputs(sizes))
        types,X,Y,G,P=structure(sizes,E0)
        Ms=list(all_matchings(G,len(X)));Us=[M for M in Ms if unique(G,M)]
        assert () in Us
        match+=len(Ms);qualified+=len(Us)
        for E in all_inputs(sizes):
            _,_,_,G0,P=structure(sizes,E);assert G0==G
            k=len(types);c=len(cliques(sizes,E))
            for z in (False,True):
                vals=Counter(maxscore(G,M,P,z) for M in Us)
                assert max(vals)<=k and vals[k]==c,(sizes,E,z,vals,c)
            full+=1
    print(full,'full weighted graph inputs, both {-1,1} and {0,1};',match,'literal matchings scanned;',qualified,'URMs')
    tests=cnt=bad=zeros=0
    for E in all_inputs((2,2,2)):
        a,b,c=high((2,2,2),E);cnt+=a;bad+=b;zeros+=c;tests+=1
    R=Random(8933)
    for _ in range(32):
        sizes=(2,2,2,2)
        # Bounds on high witnesses, not on literal total matchings.
        E={p:set(R.sample(list(product(range(2),repeat=2)),R.randint(0,3))) for p in combinations(range(4),2)}
        a,b,c=high(sizes,E);cnt+=a;bad+=b;zeros+=c;tests+=1
    print(tests,'top-score exhaustive reduced candidate tests;',cnt,'clique witnesses;',bad,'conflict 4-cycles;',zeros,'zero extensions rejected')
