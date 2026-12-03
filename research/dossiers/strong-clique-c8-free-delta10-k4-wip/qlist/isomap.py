# Map every survivor of q43search (sorted mode) to its atlas Q (cells43 list) with an explicit permutation, and check it
# by applying the permutation (native, Neon review pending). Also: 6-vertex Q's (all labelled graphs on 6 vertices with
# 12..15 edges and non-increasing degrees; QH is not applied to them) get the same treatment.
import json, itertools, networkx as nx
from networkx.generators.atlas import graph_atlas_g
from networkx.algorithms.isomorphism import GraphMatcher
gs=graph_atlas_g()
Qs=[]
for g in gs:
    n=g.number_of_nodes(); e=g.number_of_edges()
    if n in (6,7) and 12<=e<=17 and nx.is_connected(g): Qs.append((f'C{n}_{e}_{len(Qs)}',n,g))
pairs7=[(a,b) for a in range(7) for b in range(a+1,7)]
def find(h):
    for name,n,g in Qs:
        if n!=h.number_of_nodes() or g.number_of_edges()!=h.number_of_edges(): continue
        gm=GraphMatcher(h,g)
        if gm.is_isomorphic():
            p=gm.mapping  # h-vertex -> g-vertex
            assert {frozenset((p[a],p[b])) for a,b in h.edges()}=={frozenset(x) for x in g.edges()}
            return name,[p[i] for i in range(h.number_of_nodes())]
    return None,None
out=[]; used=set(); bad=0
for e in range(12,18):
    for l in open(f'survS_{e}.txt'):
        _,m,iso=l.split(); m=int(m)
        if iso=='1': continue
        h=nx.Graph(); h.add_nodes_from(range(7)); h.add_edges_from(pairs7[i] for i in range(21) if m>>i&1)
        name,perm=find(h)
        if name is None: bad+=1; continue
        used.add(name); out.append({'n':7,'e':e,'mask':m,'Q':name,'perm':perm})
# 6-vertex: all labelled with non-increasing degrees
pairs6=[(a,b) for a in range(6) for b in range(a+1,6)]
c6=0
for e in range(12,16):
    for S in itertools.combinations(range(15),e):
        h=nx.Graph(); h.add_nodes_from(range(6)); h.add_edges_from(pairs6[i] for i in S)
        d=[h.degree(v) for v in range(6)]
        if any(d[i]<d[i+1] for i in range(5)): continue
        name,perm=find(h); c6+=1
        if name is None: bad+=1; continue
        used.add(name); out.append({'n':6,'e':e,'mask':sum(1<<i for i in S),'Q':name,'perm':perm})
reps=[x for x in Qs]
print('mapped',len(out),'(6-vertex',c6,') unmapped',bad,'distinct reps used',len(used),'of list',len(Qs))
missing7=[nm for nm,n,g in Qs if nm not in used]
print('list Qs never hit (must be QH-closed for all F if 7-vertex):',len(missing7))
json.dump({'maps':out,'missing':missing7},open('isomap.json','w'))
