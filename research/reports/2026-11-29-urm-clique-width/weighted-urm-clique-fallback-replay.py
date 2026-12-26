"""Add a known unit optimum and test exact +1 counting fallback."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from itertools import product
from collections import Counter
F=SourceFileLoader('weighted',str(Path(__file__).with_name('weighted-urm-clique-replay.py'))).load_module()

def con(sizes,E):
    T,X,Y,G,P=F.structure(sizes,E)
    q=len(T);n,m=len(X),len(Y)
    fallback=frozenset((n+i,m+i) for i in range(q))
    cross=frozenset((i,m+j) for i in range(n) for j in range(q))|frozenset((n+i,j) for i in range(q) for j in range(m))
    return T,X,Y,G|fallback|cross,P|fallback,fallback

def exact(sizes,E):
    T,X,Y,G,P,Fall=con(sizes,E);q=len(T)
    cnt=Counter()
    for M in F.all_matchings(G,len(X)+q):
        z=sum(e in P for e in M)
        if z<q:continue
        if F.unique(G,M):cnt[z]+=1
    assert cnt==Counter({q:1+len(F.cliques(sizes,E))}),(sizes,E,cnt)

def top(sizes,E):
    T,X,Y,G,P,Fall=con(sizes,E);q=len(T)
    orig=P-Fall
    bag=[tuple((x,y) for x,y in orig if X[x][0]==t) for t in T]
    winners=[M for M in product(*bag) if F.unique(G,M)]+[tuple(sorted(Fall))]
    assert len(winners)==1+len(F.cliques(sizes,E))
    checks=0
    for M in winners:
        U={x for x,y in M};V={y for x,y in M}
        for e in G-set(M):
            if e[0] in U or e[1] in V:continue
            assert not F.unique(G,M+(e,)),(sizes,E,M,e)
            assert any((a,e[1]) in G and (e[0],b) in G for a,b in M)
            checks+=1
    for a,b in product(orig,Fall):
        assert not F.unique(G,(a,b))
    return checks

full=top_inputs=checks=0
for sizes in ((1,1),(1,2)):
    for E in F.all_inputs(sizes):
        exact(sizes,E);full+=1
for sizes in ((2,2),(1,1,1),(1,1,2),(2,2,2)):
    for E in F.all_inputs(sizes):
        checks+=top(sizes,E);top_inputs+=1
print(full,'full optimum fallback histograms;',top_inputs,'top-score fallback cases;',checks,'all disjoint extra edges rejected')
