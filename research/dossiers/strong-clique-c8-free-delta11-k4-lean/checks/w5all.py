import itertools, sys, networkx as nx
from networkx.generators.atlas import graph_atlas_g
exec(open('w5.py').read().split("gs=[")[0].replace("eout=int(sys.argv[1]); b0=len(sys.argv)>2",""))
gs=[g for g in graph_atlas_g() if g.number_of_nodes()==5]
for eout in (8,9,10):
  bad=[]
  for g in gs:
    F=set((min(a,b),max(a,b)) for a,b in g.edges()); dF=[g.degree(x) for x in V]
    cap=[min(11,7+dF[x]) for x in V]; need=47+len(F)-eout
    for n in itertools.product(*[range(c+1) for c in cap]):
        if sum(n)>=need and not ok(F,n): bad.append((sorted(F),n,min(n)))
  print(eout,len(bad),"minN",min(b[2] for b in bad),"Fsizes",sorted(set(len(b[0]) for b in bad)))
