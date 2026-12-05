# core-free graph levels for the (3,4) min-degree-deletion completeness route (native, Neon review pending)
import json, subprocess, networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from qh import g6
GENG = '/workspace/research/STRC6/k4d10/tools/nauty2_8_9/geng'
cores = [(int(l.split()[0]), int(l.split()[1]), [tuple(map(int, l.split()[3 + 2 * i:5 + 2 * i])) for i in range(int(l.split()[2]))]) for l in open('cores.txt')]
C5 = [nx.Graph(es) for A, n, es in cores if A <= 5]
C8 = nx.cycle_graph(8)
th = {9: 16}
for k in range(8, 0, -1): th[k] = th[k + 1] - (2 * th[k + 1]) // (k + 1)
print(th)
L = {}
for k in range(1, 9):
    out = subprocess.run([GENG, '-q', str(k), '%d:%d' % (th[k], k * (k - 1) // 2)], capture_output=True, text=True).stdout.split()
    keep = []
    for s in out:
        q, cq = g6(s); G = nx.Graph(); G.add_nodes_from(range(q)); G.add_edges_from(cq)
        if k >= 8 and GraphMatcher(G, C8).subgraph_is_monomorphic(): continue
        if any(H.number_of_nodes() <= k and GraphMatcher(G, H).subgraph_is_monomorphic() for H in C5): continue
        keep.append(s)
    L[k] = keep; print(k, th[k], len(out), len(keep), flush=True)
json.dump(L, open('levels.json', 'w'))
