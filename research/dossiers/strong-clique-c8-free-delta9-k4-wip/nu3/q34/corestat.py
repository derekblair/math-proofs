import json, networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from qh import g6, qhcert
prs = [(5, 6), (4, 6), (3, 6), (2, 6), (1, 6), (0, 6), (4, 5), (3, 5), (2, 5), (1, 5), (0, 5), (3, 4), (2, 4), (1, 4), (0, 4), (2, 3), (1, 3), (0, 3), (1, 2), (0, 2), (0, 1)]
cores = {m: nx.Graph([prs[p] for p in range(21) if m >> p & 1]) for m in [44336, 48177, 48752, 49058, 63378]}
for m, H in cores.items(): print(m, H.number_of_nodes(), H.number_of_edges(), qhcert(7, list(H.edges()))[2])
surv = {x['g6'] for x in json.load(open('surv9.json')) + json.load(open('surv8.json'))}
rest = []
for f in ['g8.g6', 'g9.g6']:
    for line in open(f):
        if line.strip() in surv: continue
        q, cq = g6(line); G = nx.Graph(); G.add_nodes_from(range(q)); G.add_edges_from(cq)
        hit = [m for m, H in cores.items() if GraphMatcher(G, H).subgraph_is_monomorphic()]
        if not hit: rest.append(dict(q=q, cq=cq, g6=line.strip()))
print('uncovered', len(rest)); json.dump(rest, open('rest.json', 'w'))
