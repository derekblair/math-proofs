import json, networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from qh import qhcert
rest = json.load(open('rest.json'))
def ok(es):
    G = nx.Graph(es); nodes = sorted(G.nodes()); r = {v: i for i, v in enumerate(nodes)}
    cq = [(r[a], r[b]) for a, b in es]; E = None
    return qhcert(len(nodes), cq, 5) is not None
cores = []
for x in rest:
    es = [tuple(e) for e in x['cq']]
    # need A<=5 always valid; check
    if not ok(es): print('needs A=6', x['g6']); continue
    changed = True
    while changed:
        changed = False
        for e in list(es):
            t = [f for f in es if f != e]
            if ok(t): es = t; changed = True; break
    H = nx.Graph(es)
    if not any(nx.is_isomorphic(H, K) for K in cores): cores.append(H)
print('cores', len(cores), [ (H.number_of_nodes(), H.number_of_edges()) for H in cores])
json.dump([sorted(H.edges()) for H in cores], open('mincores.json', 'w'))
