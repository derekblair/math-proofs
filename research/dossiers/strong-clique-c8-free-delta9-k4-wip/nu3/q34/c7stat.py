import json, networkx as nx, sys
from networkx.algorithms.isomorphism import GraphMatcher
from qh import g6
surv = {x['g6'] for x in json.load(open('surv9.json')) + json.load(open('surv8.json'))}
C7 = nx.cycle_graph(7)
cnt = {}
for f in ['g8.g6', 'g9.g6']:
    for line in open(f):
        q, cq = g6(line); G = nx.Graph(); G.add_nodes_from(range(q)); G.add_edges_from(cq)
        has = GraphMatcher(G, C7).subgraph_is_monomorphic()
        k = (f, line.strip() in surv, has); cnt[k] = cnt.get(k, 0) + 1
for k, v in sorted(cnt.items()): print(k, v)
