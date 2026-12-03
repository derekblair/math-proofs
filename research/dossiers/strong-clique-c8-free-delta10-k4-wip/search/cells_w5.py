# (5,2) with e_out in {6,7}: the 3 F-classes left by checks/w5_d10.py; Q = C-graph of the T=2 components.
# native, Neon review pending
import json, itertools, networkx as nx, typecp2
from networkx.generators.atlas import graph_atlas_g
Fs=[[(0,1),(0,2),(1,2)], [(1,3),(2,3),(3,4)]]
Qs=[('K3+K3',6,[(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)]),('K4',4,[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])]
for g in graph_atlas_g():
    if g.number_of_nodes()==5 and g.number_of_edges() in (6,7) and nx.is_connected(g):
        Qs.append((f'Q5_{g.number_of_edges()}_{len(Qs)}',5,[tuple(sorted(e)) for e in g.edges()]))
out=open('cells_w5.jsonl','a')
for F in Fs:
    for name,q,cq in Qs:
        CQ=[(a+5,b+5) for a,b in cq]
        r=typecp2.run(5,F,q=q,CQ=CQ,D=10,target=50,timeout=900,workers=2)
        rec={'F':F,'Q':name,'CQ':cq,'status':r['status'],'time':r.get('time')}
        if 'types' in r: rec['sol']={k:r[k] for k in ('coreC','coreG','types')}
        out.write(json.dumps(rec)+'\n'); out.flush(); print(F,name,r['status'],r.get('time'),flush=True)
