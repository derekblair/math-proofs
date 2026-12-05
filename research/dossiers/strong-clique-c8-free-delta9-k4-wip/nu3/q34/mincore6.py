import json, networkx as nx
from qh import qhcert, g6
rest = json.load(open('rest.json'))
def okA(es, A):
    G = nx.Graph(es); nodes = sorted(G.nodes()); r = {v: i for i, v in enumerate(nodes)}
    return qhcert(len(nodes), [(r[a], r[b]) for a, b in es], A) is not None
cores = {5: [], 6: []}; Emax = 0
for x in rest:
    es = [tuple(e) for e in x['cq']]
    A = 5 if okA(es, 5) else 6
    assert okA(es, A)
    if A == 6: Emax = max(Emax, len(es))
    ch = True
    while ch:
        ch = False
        for e in list(es):
            t = [f for f in es if f != e]
            if okA(t, A): es = t; ch = True; break
    H = nx.Graph(es)
    if not any(nx.is_isomorphic(H, K) for K in cores[A]): cores[A].append(H)
print('Emax A6', Emax)
for A in (5, 6): print(A, len(cores[A]), [(H.number_of_nodes(), H.number_of_edges()) for H in cores[A]])
json.dump({A: [sorted(H.edges()) for H in cores[A]] for A in cores}, open('mincores.json', 'w'))
