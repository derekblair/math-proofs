# |U|=5 at Delta=11: (F,n) with n_x<=min(11,7+dF), sum n >= 47+|F|-eout ; weight-8 cycle in K5 with SDR (r=min(n)-2)?
import itertools, sys, networkx as nx
from networkx.generators.atlas import graph_atlas_g
eout=int(sys.argv[1]); b0=len(sys.argv)>2
V=range(5)
cycles=[]
for L in range(3,6):
    for S in itertools.combinations(V,L):
        for p in itertools.permutations(S[1:]):
            if p[0]<p[-1]: cycles.append((S[0],)+p)
def ok(F,n):
    for c in cycles:
        L=len(c); es=[(min(c[i],c[(i+1)%L]),max(c[i],c[(i+1)%L])) for i in range(L)]
        fe=[e for e in es if e in F]
        if L+len(fe)!=8: continue
        r=sorted(max(0,min(n[a],n[b])-2) for a,b in fe)
        if all(r[i]>=i+1 for i in range(len(r))): return True
    return False
gs=[g for g in graph_atlas_g() if g.number_of_nodes()==5]
bad=[]
for g in gs:
    F=set((min(a,b),max(a,b)) for a,b in g.edges()); dF=[g.degree(x) for x in V]
    cap=[min(11,7+dF[x]) for x in V]; need=47+len(F)-eout
    for n in itertools.product(*[range(c+1) for c in cap]):
        if sum(n)!=max(need,0) and not (sum(n)>=need and False): 
            if sum(n)!=need: continue
        if b0:
            s=sorted(n)
            if not (s[0]>=4 and all(v>=6 for v in s[1:])): continue
        if not ok(F,n): bad.append((sorted(F),n))
print("eout",eout,"b0" if b0 else "", "bad",len(bad), bad[:6])
