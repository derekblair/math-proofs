# Lemma Hub' check for Q9_0/1/2 (native, Neon review pending): (i) P7-free sets contain <=1 leaf;
# (ii) every admissible (S,T) (both P7-free, S∪T cover, no S-T 6-vertex path) has all 3 hubs in S∪T; (iii) spare degrees.
import itertools, networkx as nx
exec(open('qfilter34.py').read().split('out=[]')[0])
for name,g in Qs[:3]:
    V=list(g.nodes()); hubs={v for v in V if g.degree(v)>=7}; P7=paths_k(g,7); P6=paths_k(g,6)
    free=[frozenset(S) for r in range(len(V)+1) for S in itertools.combinations(V,r) if all(frozenset(p) not in P7 for p in itertools.combinations(S,2))]
    E=list(g.edges()); cover=lambda X: all(a in X or b in X for a,b in E)
    adm=[(S,T) for S in free for T in free if cover(S|T) and not any(p!=q and frozenset((p,q)) in P6 for p in S for q in T)]
    print(name,'hubs',sorted(hubs),'maxleaf',max(len(S-hubs) for S in free),'#adm',len(adm),
          'all-hubs-in-union',all(hubs<=S|T for S,T in adm),'spare',[10-g.degree(h) for h in sorted(hubs)])
