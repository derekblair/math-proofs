# Consistency of q43search+isomap with qfilter43b (independent Python QH): a list Q is hit by a survivor iff it is NOT
# QH-closed for every F at its e (A >= Mreq or an admissible pair), or it is 6-vertex. native, Neon review pending.
import json, itertools, networkx as nx, sys
sys.path.insert(0,'/workspace/research/STRC6/k4d10/search')
from networkx.generators.atlas import graph_atlas_g
exec(open('/workspace/research/STRC6/k4d10/search/qfilter43b.py').read().split("def badvecsF")[0].split("sys.argv=['x','0','0']")[0])
def paths_k(g,k):
    P=set()
    for p in itertools.permutations(g.nodes(),k):
        if p[0]<p[-1] and all(g.has_edge(p[i],p[i+1]) for i in range(k-1)): P.add(frozenset((p[0],p[-1])))
    return P
src=open('/workspace/research/STRC6/k4d10/search/qfilter43b.py').read()
exec(src[src.index('def analyse'):src.index('def badvecsF')])
M={int(k):v for k,v in json.load(open('mreq.json')).items()}
gs=graph_atlas_g(); Qs=[]
for g in gs:
    n=g.number_of_nodes(); e=g.number_of_edges()
    if n in (6,7) and 12<=e<=17 and nx.is_connected(g): Qs.append((f'C{n}_{e}_{len(Qs)}',n,g))
used={x['Q'] for x in json.load(open('isomap.json'))['maps']}
qf=json.load(open('/workspace/research/STRC6/k4d10/search/qfilter43b.json'))
openQ={j[0] for j in qf['open']}
bad=0
for name,n,g in Qs:
    if n==6: exp=True
    else:
        A,pairOK=analyse(sorted(tuple(sorted(x)) for x in g.edges()))
        exp= pairOK or A>=M[g.number_of_edges()]
    if exp!=(name in used): bad+=1; print('MISMATCH',name,exp)
    if name in openQ and name not in used: bad+=1; print('OPENJOB NOT HIT',name)
print('list',len(Qs),'hit',len(used),'mismatches',bad,'Qs with an open job',len(openQ))
