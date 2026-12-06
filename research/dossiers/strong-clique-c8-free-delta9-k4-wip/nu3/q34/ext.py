# simulate the min-degree-deletion extension L_k -> level k+1 (native, Neon review pending)
import json, sys, itertools, collections, networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from qh import g6
k = int(sys.argv[1]); thn = int(sys.argv[2]); Emax = int(sys.argv[3])
L = json.load(open('levels.json'))[str(k)]
cores = [(int(l.split()[0]), [tuple(map(int, l.split()[3 + 2 * i:5 + 2 * i])) for i in range(int(l.split()[2]))]) for l in open('cores.txt')]
C5 = [nx.Graph(es) for A, es in cores if A <= 5]; C6 = [nx.Graph(es) for A, es in cores if A == 6]
n = k + 1
def hasc8(adj):
    def dfs(s, x, seen, ln):
        if ln == 8: return s in adj[x]
        return any(dfs(s, y, seen | {y}, ln + 1) for y in adj[x] if y > s and y not in seen)
    return any(dfs(s, s, {s}, 1) for s in range(n))
stat = collections.Counter(); classes = {}
for s in L:
    q, cq = g6(s); assert q == k
    for d in range(0, k + 1):
        for N in itertools.combinations(range(k), d):
            E = len(cq) + d
            if E < thn or E > Emax: stat['cnt'] += 1; continue
            es = cq + [(a, k) for a in N]
            deg = [0] * n
            for a, b in es: deg[a] += 1; deg[b] += 1
            if min(deg[:k]) < d: stat['deg'] += 1; continue
            adj = [set() for _ in range(n)]
            for a, b in es: adj[a].add(b); adj[b].add(a)
            if n >= 8 and hasc8(adj): stat['c8'] += 1; continue
            G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(es)
            if any(GraphMatcher(G, H).subgraph_is_monomorphic() for H in C5): stat['core5'] += 1; continue
            h = nx.weisfeiler_lehman_graph_hash(G, iterations=3)
            b = classes.setdefault(h, [])
            for H in b:
                if nx.is_isomorphic(G, H): break
            else: b.append(G)
            stat['new'] += 1
reps = [G for b in classes.values() for G in b]
print(k, '->', n, dict(stat), 'classes', len(reps))
out = []
for G in reps:
    E = G.number_of_edges(); conn = nx.is_connected(G)
    c6 = any(GraphMatcher(G, H).subgraph_is_monomorphic() for H in C6)
    out.append(dict(E=E, conn=conn, c6=c6, cq=sorted(G.edges())))
print(collections.Counter((x['E'], x['conn'], x['c6']) for x in out))
json.dump(out, open('ext_%d.json' % n, 'w'))
