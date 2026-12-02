import itertools, sys, collections
from abs import graphs_on, orbits
from ext import bad_ext
def k4p_closes(G,u,n):
    cap=[10-G.degree(v) for v in range(u)]
    for K in itertools.combinations(range(u),4):
        if not all(G.has_edge(a,b) for a,b in itertools.combinations(K,2)): continue
        for v in range(u):
            if v in K or any(G.has_edge(v,t) for t in K): continue
            R=[max(0,min(n[t],n[v])-2) for t in K]
            if all(r>=3 for r in R) and sum(R)>cap[v]: return True
    return False
u=5
for eo in range(6,11):
    rem=collections.Counter(); tot=0; closed=0
    for G in graphs_on(u):
        b=bad_ext(G,u,eo)
        if not b: continue
        for o in orbits(G,u,b):
            tot+=1
            if k4p_closes(G,u,o): closed+=1
            else: rem[tuple(sorted(G.edges()))]+=1
    print("e_out",eo,"ext-bad orbits",tot,"closed by K4P",closed,"residual",tot-closed)
    if eo>=8:
        for g,c in rem.items(): print("    G[U]=",g,"residual orbits",c)
