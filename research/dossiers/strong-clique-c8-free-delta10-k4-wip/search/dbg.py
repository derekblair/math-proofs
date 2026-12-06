exec(open('star43.py').read().split("r=json.load")[0])
import networkx as nx
for name,lab in [('C7_13_165','PRPRRRR'),('C7_14_262','PRRPRRR')]:
    q,cq=QD[name]; print(name,cq)
    g=nx.Graph(); g.add_edges_from(cq); print('deg',dict(g.degree()))
    P6=paths_k(g,6);P7=paths_k(g,7)
    PL=[i for i,c in enumerate(lab) if c=='P']; print(PL, frozenset(PL) in P6, frozenset(PL) in P7, g.has_edge(*PL))
