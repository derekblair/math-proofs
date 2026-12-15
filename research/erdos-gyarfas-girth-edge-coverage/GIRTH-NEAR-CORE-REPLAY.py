"""Exhaust the near-girth exceptional overlap core, literal path expansions."""
from collections import Counter
from itertools import product,combinations

GREEN=((0,1),(2,3)); RED=((0,2),(1,3)); OTHER=((0,3),(1,2))
def expand(edges):
    G=[set() for _ in range(4)]
    for ((u,v),w) in edges:
        a=u
        for _ in range(w-1):
            b=len(G); G.append({a});G[a].add(b);a=b
        if v in G[a]:return None
        G[a].add(v);G[v].add(a)
    return G

def spectrum(G):
    sizes=set()
    for x in range(len(G)):
        def go(v,seen,k):
            for w in G[v]:
                if w==x:
                    if k>=3:sizes.add(k)
                elif w>x and w not in seen:go(w,seen|{w},k+1)
        go(x,{x},1)
    return sizes

def core(L,t,parallel,r1,b1):
    total=L-1-t
    R=(r1,total-r1); B=(b1,total-b1)
    M=RED if parallel else OTHER
    weights=list(zip(GREEN,(1,t)))+list(zip(RED,R))+list(zip(M,B))
    assert all(w>0 for _,w in weights)
    G=expand(weights)
    if G is None:return None
    assert set(map(len,G))<={2,3}
    return spectrum(G)

for L in (5,9,17,33):
    totals=Counter(); lower_controls=Counter()
    # When there is only one common edge, literal weighted theta gives C_(2L−2).
    theta=expand([((0,1),1),((0,1),L-1),((0,1),L-1)])
    assert spectrum(theta)=={L,2*L-2}
    for t,parallel in product((1,2),(False,True)):
        for r1,b1 in product(range(1,L-1-t),repeat=2):
            S=core(L,t,parallel,r1,b1)
            kind='parallel' if parallel else 'K4'
            if S is None:totals[kind,t,'nonsimple']+=1;continue
            assert L in S
            if min(S)<L-2:
                totals[kind,t,'rejected by girth']+=1
                if (L-1 not in S and 2*L-2 not in S):
                    lower_controls[min(S)]+=1
                continue
            assert L-1 in S or 2*L-2 in S
            totals[kind,t,'near-girth accepted']+=1
    print('L',L,'one-overlap theta OK')
    for k,v in sorted(totals.items()):print('  ', k,v)
    print('  targetless excluded controls by GIRTH',dict(sorted(lower_controls.items())))
