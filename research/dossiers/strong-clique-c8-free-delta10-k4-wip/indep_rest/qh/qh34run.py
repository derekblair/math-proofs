import networkx as nx, json, collections
from networkx.generators.atlas import graph_atlas_g
from qh43 import Qinfo
doc=json.load(open('../../search/qfilter34.json'))
Qs=[nx.from_graph6_bytes(l.strip().encode()) for l in open('q9.g6')]
atl=[g for g in graph_atlas_g() if g.number_of_nodes()==7 and g.number_of_edges()==4]
for M in atl:
    Qs.append(nx.disjoint_union(nx.complement(M),nx.complete_graph(3)))
mine=[]
for Q in Qs:
    e=Q.number_of_edges(); A,adm=Qinfo(Q)
    # closure: for every G[U] on 3 vertices with e_U<=e-20 : need=50-eU-e ; vector n_x<=min(cap,A)
    closed=True
    for eU in range(0,4):
        if eU>e-20: continue
        need=50-eU-e
        deg_ok=True
        # caps for G[U] graphs on 3 vertices with eU edges: sum cap=30-2eU; max per x <=10
        if need<=30-2*eU and 3*A>=need: closed=False   # (necessary condition; exact below)
    mine.append((Q.number_of_nodes(),e,A,bool(adm),(not adm) and closed))
print(collections.Counter((n,e,A,a,c) for n,e,A,a,c in mine))
print('doc:',collections.Counter((x[1],x[2],x[3],x[4]) for x in doc))
