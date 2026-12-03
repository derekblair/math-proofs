# Neon brainstorm/plan, not a proof; native review pending
"""Section (0) sanity check for k=4, Delta=9: is |C| <= 42 true?
Checks structured candidates (hairy cliques, clique gluings, complete bipartite + extensions,
blow-ups of small graphs / cycles of cliques, K_{3,b}-type, K7/K6/K5 gluings, C8-free dense cores + hairs)
and verifies C8-freeness, Delta <= 9, and strong-clique size |C|."""

import itertools
import networkx as nx

D = 9

def is_c8_free(G):
    # Exact C8 check via DFS of 7-edge simple paths between adjacent vertices
    adj = {u: set(G.neighbors(u)) for u in G.nodes()}
    nodes = list(G.nodes())
    idx = {u: i for i, u in enumerate(nodes)}
    # Check for each edge (u, v) with idx[u] < idx[v] if there is a 7-edge path from u to v
    # using only vertices with idx > idx[u] (canonical lowest vertex u, second lowest? even simpler: idx >= idx[u])
    for u in nodes:
        iu = idx[u]
        # DFS from u for 7 steps, all internal vertices > iu, end in adj[u] with idx > iu
        nbrs_u = {w for w in adj[u] if idx[w] > iu}
        if len(nbrs_u) < 2:
            continue
        # start at w1 in nbrs_u, end at w2 in nbrs_u with idx[w2] > idx[w1]
        for w1 in nbrs_u:
            iw1 = idx[w1]
            # need 6-edge path from w1 to some w2 in nbrs_u with idx[w2] > iw1 avoiding u and vertices <= iu
            stack = [(w1, (1 << iu) | (1 << iw1), 1)]
            while stack:
                x, mask, d = stack.pop()
                if d == 6:
                    for y in adj[x]:
                        iy = idx[y]
                        if y in nbrs_u and iy > iw1 and not ((mask >> iy) & 1):
                            return False
                    continue
                for y in adj[x]:
                    iy = idx[y]
                    if iy > iu and not ((mask >> iy) & 1):
                        stack.append((y, mask | (1 << iy), d + 1))
    return True

def max_strong_clique_given_G(G):
    # Compute maximum clique in L(G)^2 using networkx find_cliques (exact for small/medium graphs)
    E = [tuple(sorted(e)) for e in G.edges()]
    adj = {u: set(G.neighbors(u)) for u in G.nodes()}
    LG2 = nx.Graph()
    LG2.add_nodes_from(range(len(E)))
    for i in range(len(E)):
        a, b = E[i]
        for j in range(i + 1, len(E)):
            c, d = E[j]
            if a == c or a == d or b == c or b == d or (c in adj[a]) or (d in adj[a]) or (c in adj[b]) or (d in adj[b]):
                LG2.add_edge(i, j)
    # exact max clique if small enough, else greedy/exact
    if len(E) <= 85:
        best = 0
        for cl in nx.find_cliques(LG2):
            if len(cl) > best:
                best = len(cl)
        return best
    else:
        return nx.approximation.max_clique(LG2).__len__()

def check_graph(name, G, C=None):
    deg = max((d for _, d in G.degree()), default=0)
    if deg > D:
        return (name, f"FAIL deg={deg}>{D}", 0)
    if not is_c8_free(G):
        return (name, "FAIL has C8", 0)
    if C is not None:
        # verify C is subset of E(G) and strong clique
        adj = {u: set(G.neighbors(u)) for u in G.nodes()}
        for a, b in C:
            if b not in adj[a]:
                return (name, "FAIL C not subset E", 0)
        Clist = list(C)
        for i in range(len(Clist)):
            a, b = Clist[i]
            for j in range(i + 1, len(Clist)):
                c, d = Clist[j]
                if not (len({a,b,c,d}) < 4 or c in adj[a] or d in adj[a] or c in adj[b] or d in adj[b]):
                    return (name, "FAIL C not strong", 0)
        return (name, f"OK deg={deg} n={G.number_of_nodes()} m={G.number_of_edges()}", len(C))
    else:
        val = max_strong_clique_given_G(G)
        return (name, f"OK deg={deg} n={G.number_of_nodes()} m={G.number_of_edges()}", val)

results = []

# 1. Hairy K_r for r = 1..7
for r in range(1, 8):
    G = nx.complete_graph(r)
    nxt = r
    C = set(G.edges())
    for u in range(r):
        for _ in range(D - (r - 1)):
            G.add_edge(u, nxt)
            C.add((u, nxt))
            nxt += 1
    results.append(check_graph(f"Hairy K_{r}", G, C))

# 2. Hairy (K_7 - M) for small M? No, if u not adj v in K_7, pendant edges at u and v aren't strong!
# Check K_7 - e with shared leaves between non-adjacent endpoints:
for s in range(1, 5):
    G = nx.complete_graph(7)
    G.remove_edge(0, 1)
    C = set(G.edges())
    nxt = 7
    # 0 and 1 can share leaves, or have leaves only on 0 (not 1)
    # Wait: if 0 and 1 share t leaves, each leaf has degree 2, edge 0-l and 1-l are adjacent to each other and to 2..6? No, 0-l and 2-w are joined by 0-2!
    # What about 0-l1 and 1-l2? l1 != l2: 0~l1, 1~l2, 0!~1, l1~1! So 0-l1 and 1-l2 ARE joined by 1-l1!
    # Wait: does sharing >= 2 leaves create a C8?!
    # 0 - l1 - 1 - 2 - 3 - 4 - 5 - 6 - 0 is C8!!
    for _ in range(s):
        G.add_edge(0, nxt); G.add_edge(1, nxt)
        C.add((0, nxt)); C.add((1, nxt))
        nxt += 1
    for u in range(2, 7):
        for _ in range(D - 6):
            G.add_edge(u, nxt); C.add((u, nxt)); nxt += 1
    results.append(check_graph(f"K7-e + {s} shared leaves", G, C))

# 3. Blow-ups of C_5, C_6, C_7, K_3, K_4, K_{2,3}, etc.
# Blow-up of C_5: parts a,b,c,d,e. Every edge in C_5 blowup is at distance <= 2 in L(G)?
# Wait: in C_5, opposite edges (12 and 34) are at distance 1 (joined by 23), so ALL edges of a blowup of C_5 form a strong clique!
# Wait: is a blow-up of C_5 C_8-free?!
# If parts have sizes (a,b,c,d,e), when does it avoid C_8?
# Any blow-up of C_5 with sum of sizes <= 7 is trivially C_8-free. What if sum >= 8?
# Wait: in a blow-up of C_5, can we have C_8? C_8 is bipartite (even cycle), wait C_5 is non-bipartite, a closed walk of length 8 in C_5:
# 0-1-2-1-0-4-3-4-0! That needs sizes >= (2,2,1,1,2) -> 8 vertices!
# Let's test all blow-ups of C_5 with max degree <= 9 and no C_8!
best_c5 = (0, None)
for a in range(1, 10):
    for b in range(1, 10 - a + 1):
        for c in range(1, 10 - b + 1):
            for d in range(1, 10 - c + 1):
                for e in range(1, min(10 - d, 10 - a) + 1):
                    sizes = (a, b, c, d, e)
                    if max(e+b, a+c, b+d, c+e, d+a) > D:
                        continue
                    edges = a*b + b*c + c*d + d*e + e*a
                    if edges <= best_c5[0]:
                        continue
                    # build graph
                    G = nx.Graph()
                    off = [0]
                    for s in sizes: off.append(off[-1] + s)
                    for i in range(5):
                        j = (i + 1) % 5
                        for u in range(off[i], off[i+1]):
                            for v in range(off[j], off[j+1]):
                                G.add_edge(u, v)
                    if is_c8_free(G):
                        best_c5 = (edges, sizes)
results.append((f"Best C5-blowup {best_c5[1]}", f"OK C8-free deg<=9", best_c5[0]))

# 3b. Blow-up of C_5 with cliques inside parts?
best_c5k = (0, None)
for sizes in itertools.product(range(1, 6), repeat=5):
    if sizes != min(sizes[i:]+sizes[:i] for i in range(5)):
        continue
    # degrees if parts are cliques: (s_i - 1) + s_{i-1} + s_{i+1} <= D
    if any(sizes[i] - 1 + sizes[(i-1)%5] + sizes[(i+1)%5] > D for i in range(5)):
        continue
    edges = sum(s*(s-1)//2 for s in sizes) + sum(sizes[i]*sizes[(i+1)%5] for i in range(5))
    if edges <= best_c5k[0]:
        continue
    G = nx.Graph()
    off = [0]
    for s in sizes: off.append(off[-1] + s)
    for i in range(5):
        for u, v in itertools.combinations(range(off[i], off[i+1]), 2):
            G.add_edge(u, v)
        j = (i + 1) % 5
        for u in range(off[i], off[i+1]):
            for v in range(off[j], off[j+1]):
                G.add_edge(u, v)
    if is_c8_free(G):
        best_c5k = (edges, sizes)
results.append((f"Best C5-clique-blowup {best_c5k[1]}", f"OK C8-free deg<=9", best_c5k[0]))

# 4. Complete bipartite K_{a,b} and K_{a,b} + clique on one side + pendants
for a in range(1, 5):
    for b in range(a, D + 1):
        G = nx.complete_bipartite_graph(a, b)
        if is_c8_free(G) and max(d for _, d in G.degree()) <= D:
            # all edges of K_{a,b} form a strong clique
            results.append(check_graph(f"K_{{{a},{b}}}", G, set(G.edges())))

# 4b. K_a join I_b (all edges form a strong clique; wait: add pendants to K_a vertices up to D)
for a in range(1, 7):
    for b in range(1, D - (a - 1) + 1):
        G = nx.Graph()
        for u, v in itertools.combinations(range(a), 2): G.add_edge(u, v)
        for u in range(a):
            for v in range(a, a + b):
                G.add_edge(u, v)
        C = set(G.edges())
        nxt = a + b
        for u in range(a):
            while G.degree(u) < D:
                G.add_edge(u, nxt); C.add((u, nxt)); nxt += 1
        if is_c8_free(G):
            results.append(check_graph(f"Hairy (K_{a} v I_{b})", G, C))

# 5. Gluing two cliques K_a and K_b sharing s vertices (e.g. K6.K6, K6.K5, K5.K5, K7.K3, etc.)
# plus pendants on the shared vertices (since pendants on non-shared vertices in different cliques aren't strong!)
for a in range(3, 8):
    for b in range(3, a + 1):
        for s in range(1, b):
            # vertices: shared 0..s-1, A-only s..a-1, B-only a..a+b-s-1
            G = nx.Graph()
            A = list(range(a))
            B = list(range(s)) + list(range(a, a + b - s))
            for u, v in itertools.combinations(A, 2): G.add_edge(u, v)
            for u, v in itertools.combinations(B, 2): G.add_edge(u, v)
            if max(d for _, d in G.degree()) > D: continue
            if not is_c8_free(G): continue
            # max strong clique on G + pendants at shared vertices
            C = set(G.edges())
            nxt = a + b - s
            for u in range(s):
                while G.degree(u) < D:
                    G.add_edge(u, nxt); C.add((u, nxt)); nxt += 1
            # wait: is C a strong clique? Edge in A-only and edge in B-only are NOT joined!
            # So we must compute actual max strong clique!
            res = check_graph(f"K_{a} cap_{s} K_{b} + shared hairs", G)
            if res[2] >= 25:
                results.append(res)

# 6. General clique-join: K_s join (K_{a1} + K_{a2} + ... + K_{ar}) (windmill / generalized hairy clique)
# Wait: for two edges in different K_{ai} to be at distance <= 1, can't happen! So edges ONLY inside K_{ai} can't BOTH be in C!
# Only edges touching K_s + edges inside ONE K_{ai} can be in C!
# Wait: what if we take K_s join (t copies of K_2) where s=3? Wait: edges inside distinct K_2's don't touch each other!
# What about K_3 join (K_2 + I_r)? Only ONE K_2's edge can be in C, plus all edges touching K_3!
# Let's check K_3 join (K_2 + I_r) + hairs:
# K_3 vertices have deg <= 9: deg in K_3 is 2, so each K_3 vertex can have 7 outside edges -> 3 + 21 + 1 = 25.

# 7. What about the G_k^{(t)} family (6D - 14 = 40 at D=9)? Let's check what gives 40 at D=9!
# Hairy K6 gives 15 + 6*(9-5) = 15 + 24 = 39!
# Wait: what gives 40? Take K_6 (15 edges) + 2 vertices a, b adjacent to all of ... no, that's K_8.
# Take K_5 (10) + K_2 (1) completely joined to K_5 -> K_7!
# Wait: what about 6 vertices forming K_6 - e (14 edges) + ...
# Let's check: take K_3 + K_3 completely joined minus a matching? No, that has C_6, wait with hairs:
# What about C_4 blowup? K_{a,b} with cliques? Wait: in a C_4 blowup of (a,b,c,d), all edges form a strong clique ONLY if opposite edges are joined -> that's K_{a+c, b+d}!
# What about K_3 blowup (complete tripartite K_{a,b,c})? Every pair of edges in K_{a,b,c} is at distance <= 1!
best_tri = (0, None)
for a in range(1, 10):
    for b in range(a, 10):
        for c in range(b, 10):
            if a + b > D or a + c > D or b + c > D: continue
            G = nx.complete_multipartite_graph(a, b, c)
            if is_c8_free(G):
                m = G.number_of_edges()
                if m > best_tri[0]:
                    best_tri = (m, (a, b, c))
results.append((f"Best complete tripartite {best_tri[1]}", "OK C8-free deg<=9", best_tri[0]))

# 8. Complete multipartite with <= 7 parts and C8-free (and optional pendants on a dominating set)
# Wait: K_{2,2,2,1} is 7 vertices (20 edges), wait K_7 is better.
# What about 8-vertex C8-free graphs with max edges (ex(8, C8) = 22)?
# Extremal 8-vertex C8-free is K_7 + pendant edge (22 edges) -> with hairs at K_7 = hairy K_7 (42)!
# What about 9-vertex C8-free with max edges (ex(9, C8) = 24): K_7 + K_3 sharing 1 vertex?
# Wait: K_7 (21) + K_3 (3) sharing 1 vertex: edge of K_3 not touching K_7 is NOT joined to edges of K_7 not touching the cut vertex!
# What about K_3 join I_6 (21 edges) -> with deg<=9, hubs have deg 8, so 1 hair each -> 21 + 3 = 24.
# What about 10-vertex, 11-vertex (K_6.K_6 has 30 edges, cut vertex has deg 10 > 9! Wait: K_5.K_6 has 10+15=25 edges, cut deg 9!).
# In K_5.K_6 (10 vertices, 25 edges), an edge in K_5-s and an edge in K_6-s are NOT at distance <= 1!
# Wait: what is max strong clique of K_5.K_6? It's all edges of K_6 (15) + 4 edges from s into K_5 = 19!
# Wait: what about 2K_5 sharing a vertex (K_5.K_5, 9 vertices, 20 edges, cut deg 8)?
# What about adding ALL cross edges between K_5-s and K_5-s? That creates C_8.

# 9. Check the Erdős-Nešetřil / Chung-Gyárfás-Tuza-Trotter construction for C_{2k}-free:
# Wait: Chung-Gyárfás-Tuza-Trotter (1990) showed for C_4-free (2K_2-free? no, induced matching):
# Wait for C_6-free (k=3): hairy K_5 gives 5(D-2) = 5D - 10; wait no, for k=3, K_5 is 5 vertices, 10 + 5(D-4) = 5D - 10!
# What about bipartite blow-up of C_5? For C_4-free (k=2), C_5 blowup gives 5/4 D^2!
# Wait: why doesn't a blowup of C_5 beat 42 at D=9 for C_8-free?!
# We just checked all C_5 blowups above! Wait: let's see what best_c5 returned!
# Also check blow-up of K_5 minus a matching, Petersen, etc. - wait in Petersen, diam(L(G)) = 3 so not all edges are strong!
# What graphs H have L(H)^2 = complete (i.e., every two edges of H are at distance <= 1, i.e., H is 2K_2-free? Wait: NO!
# Two edges at distance <= 1 in G means they are NOT an induced 2K_2! Wait: if e=ab, f=cd have NO edge between {a,b} and {c,d}, that's an induced 2K_2!
# YES! A graph H whose ENTIRE edge set is a strong clique in H is literally a 2K_2-FREE GRAPH!
# WAIT A SECOND!
# If C = E(G), then G is (C_8, 2K_2)-free with max degree <= 9!
# Wait: C can be a PROPER subset of E(G), where G has extra edges not in C (like in G[U] or joining C-edges).
# Even better: what is the max number of edges in a (2K_2, C_8)-free graph with Delta <= 9?
# Remember: a 2K_2-free graph has no induced 2K_2, so its edges can have a big clique + independent set, or C_5 blowup, or K_{a,b}!
# What if G is a blow-up of a 2K_2-free graph (which is itself 2K_2-free if parts are independent sets, or cliques)?
#Wait: ALL 2K_2-free graphs on <= 7 vertices are already C_8-free!
# What about a 2K_2-free graph on 8+ vertices that is C_8-free and has Delta <= 9?
# E.g. split graphs (K_a + I_b with arbitrary edges between K_a and I_b, or K_a + I_b where every vertex of I_b has degree <= 1 -> hairy K_a, or degree >= 2).
# Let's test split graphs with K_a (a <= 7) and I_b (arbitrary degrees into K_a) avoiding C_8!
# If a = 7 (K_7), every vertex in I_b can have degree AT MOST 1 into K_7 (since K_7 is Hamilton-connected -> 2 neighbors give C_8!).
# So for a = 7, max edges = 21 + 7*(D-6) = 42!
# What if a = 6 (K_6)? A vertex in I_b can have degree 1, 2, 3, 4, 5, 6 into K_6!
# Wait: if TWO vertices w1, w2 in I_b have edges to K_6 such that there is a 6-vertex path in K_6 between a neighbor of w1 and a neighbor of w2?
# Wait: K_6 has 6 vertices! Adding w1 and w2 makes 8 vertices!
# If w1 has deg >= 2 into K_6 and w2 has deg >= 2 into K_6, can we find a C_8?
# Yes: pick distinct u1, v1 in N(w1) and distinct u2, v2 in N(w2) with {u1,v1} disjoint from {u2,v2}?
# Wait: if N(w1) = N(w2) = {0, 1} (BOTH w1 and w2 ONLY adjacent to {0, 1} in K_6!):
# Then {w1, w2} is a twin pair of degree 2 into {0, 1}. Can there be a C_8?
# Any C_8 must use w1 and w2 (since K_6 has 6 vertices), so it must enter and leave w1 via {0, 1} and enter and leave w2 via {0, 1}!
# That forms a C_4 (0 - w1 - 1 - w2 - 0), impossible to include the other 4 vertices of K_6 in a simple C_8!!
# WHOA!! CHECK THAT!!
# Take K_6 on {0,1,2,3,4,5}, and attach r vertices of I_b ALL adjacent to {0, 1} ONLY (so each w in I_b has degree 2, into {0,1})!
# Wait: if r = 4 (since 0 and 1 have deg 5 in K_6, they can each have 4 neighbors in I_b, total deg 9!):
# Edges inside K_6: 15.
# Edges between {0,1} and I_4: 2 * 4 = 8.
# Pendant edges at {2,3,4,5}: 4 * (9 - 5) = 16.
# Total edges: 15 + 8 + 16 = 39! (Wait: every edge touches K_6 so it's a strong clique! Wait: 39 < 42, same as hairy K_6!)
# What if we add a K_2 inside I_4? That makes {0,1,w1,w2} a K_4, and 0-w1-w2-1-2-3-4-5-0 is a C_8!
# What if N(w1) = {0,1,2} (size 3) and ALL w in I_b have N(w) subset {0,1,2}?
# Wait: with 2 vertices w1, w2 having N(w1)=N(w2)={0,1,2}, can we get a C_8?
# 0 - w1 - 1 - w2 - 2 - 3 - 4 - 5 - 0! YES! That's 8 vertices (0,w1,1,w2,2,3,4,5)!
# So in a split graph K_6 + I_b, to avoid C_8, vertices of I_b with deg >= 2 can only attach to a 2-subset {0,1}, and that doesn't add MORE edges than pendants (each vertex in {0,1} still has degree <= 9, so sum of degrees in K_6 is <= 6*9 = 54 -> edges <= 15 + (54 - 30) = 39)!
# WAIT A SECOND! Look at that degree bound for ANY split graph K_a + I_b:
# Every edge meets K_a, so |E| = C(a,2) + sum_{u in K_a} (deg(u) - (a-1)) <= a*D - C(a,2)!
# Let's check a*D - C(a,2) for D = 9:
# a=1: 9; a=2: 17; a=3: 24; a=4: 30; a=5: 35; a=6: 39; a=7: 42; a=8: 44 (contains K_8 -> C_8!).
# EVEN WITHOUT ANY C_8 CONSTRAINT, for a <= 7, a split graph K_a + I_b has at most 42 edges!!
# Wait: what if K_a is NOT a clique (has non-edges F), so sum_{u in U} deg(u) - e(G[U]) = 9a - e(G[U]) can be LARGER than a*9 - C(a,2)?!
# Aha! That's literally the Tutte-Berge barrier U with |U| <= 7!
# If |U| = 7 and G[U] has non-edges F, then C_in + sum n_x <= 7*9 - e(G[U]) = 63 - (21 - |F|) = 42 + |F|!
# That's why we MUST also test graphs with G[U] = K_7 - F (for small and medium F) and non-split graphs!

# 10. Test non-clique U of size 7 (and 6, 5, 4) with shared neighbors in W (bipartite-like / Tutte-Berge cell (7,0) candidates)
# Example: U = K_7 - M where pairs in M share common neighbors in W!
# If U = K_7 - {01} (20 edges), and 0, 1 share 4 common neighbors w1..w4: wait 0-w1-1-2-3-4-5-6-0 is ALREADY a C_8!
# Because K_7 - e still has a Hamilton 0-1 path of length 6 (7 vertices), so ANY single common neighbor of 0 and 1 creates C_8!!
# Wait: what if U = K_7 - F has NO Hamilton path between x and y for xy in F?
# That needs |F| >= 4 (since K_7 - 3 edges is Hamilton-connected, HC7-3!).
# What if G[U] = K_3 + K_4 (disconnected, |F| = 12)?
# Then any common neighbor of x in K_3 and y in K_4: can we get a C_8?
# Wait: K_4 has 4 vertices, K_3 has 3 vertices, plus 1 vertex w = 8 vertices! If w sees K_3 and K_4, no C_8 if w has only 1 neighbor in each?
# Wait: if EVERY x in K_3 and y in K_4 share neighbors, we need NO C_8!
# Let's test G[U] = K_4 + 3K_1, K_3 + K_3 + K_1, K_5 + 2K_1, K_{a,b} in U, etc., using both constructive search and SA/MaxSAT!

# Test: G = K_3,3 + hairs? No, let's test K_r + K_s with shared W-vertices in general.
# Take U = A (clique of size a) + B (clique of size b), a+b = 7, plus W-vertices each adjacent to some subset of U.
for a in range(1, 7):
    b = 7 - a
    # try W of size r, each vertex in W adjacent to ALL of U? (No, that's K_7+...)
    # try W = W_1 (adjacent to all of A and 1 of B? no, try bipartite K_{7, r}?)
    # Wait: K_{7, r} has C_8 as soon as r >= 4 (K_{4,4} has C_8)!
    # With r = 3: K_{7, 3} has 21 edges (deg 7 <= 9), and we can add edges inside the 7-side!
    # Wait: if we take K_{3, 7} (side L of size 3, side R of size 7), max degree in L is 7, in R is 3.
    # Can we add edges in L (up to K_3, deg becomes 9) AND edges in R?
    # If L = K_3 (deg 9) and R has edges: any matching of size 2 in R gives a C_8 with L (3 + 4 + 1 = 8)!
    # A K_3 in R gives a C_8 with L? Wait: in R={0,1,2,3,4,5,6}, if {0,1,2} is K_3, then L={a,b,c}:
    # a-0-1-2-b-3-c-4-a -> 8 vertices! YES!
    # What if R has ONLY a star K_{1, s} centered at 0?
    # Then a-0-1-b-2-c-3-a is C_7 (no 0-edge used twice). Can we use 2 edges of the star? 1-0-2 uses 3 vertices of R, plus 3 of L = 6, plus 2 more of R:
    # a-1-0-2-b-3-c-4-a -> 8 vertices!! YES, even P_3 in R creates a C_8 with K_{3,7}!
    # So in K_{3,7}, R can have AT MOST 1 edge! Giving 3 (L) + 21 (L-R) + 1 (R) = 25 edges.
    pass

# Let's check ALL 4-vertex, 5-vertex, 6-vertex, 7-vertex complete-ish cores glued with K_3, K_4, K_5, K_6!
# E.g., K_6 + K_6 sharing s vertices, K_5 + K_5 + K_5 sharing a vertex (windmill), etc.
# Wait: in a windmill of r copies of K_t sharing 1 vertex, only ONE copy's internal edges + all edges at the center can be in C!
# Max = C(t,2) + (D - (t-1)) = C(t,2) + D - t + 1 (for t=7, D=9: 21 + 3 = 24).

# What about the G_k^{(t)} family from the literature (Wait: what IS the 6D - 14 = 46 at D=10, 40 at D=9 family?)
# Let's check! If C has size 6D - 14: at D=9 that's 40; at D=10 that's 46.
# Look at 6D - 14 = 6(D - 4) + 10 = C(5,2) + 5(D-4) + (D-4)?
# Wait: take K_5 (10 edges), add vertex x adjacent to ALL of K_5 (5 edges) -> that's K_6 (15 edges).
# Wait: 6D - 14: for D=5 -> 16! Wait: a graph with Delta=5 and strong clique 16?!
# C_5 blowup with parts (2,2,2,2,2) has Delta=4 and 20 edges? Wait: (2,2,2,2,2) HAS a C_8 (0-1-2-1'-0'-4-3-4'-0)!
# Wait: (2,2,2,2,1) has 9 vertices, Delta=4: does it have a C_8?
# Wait: 6*5 - 14 = 16! What C_8-free graph has Delta=5 and strong clique 16?
# K_5 (10) + 5*1 = 15 (hairy K_5). Plus 1 = 16!
# Wait: K_{3,3} with 1 edge? No, deg 4 -> 10 edges.
# K_4 + 4*2 = 14.
# Hairy K_6 at D=5 is just K_6 = 15!
# What has 16 edges, C_8-free, Delta=5, strong clique 16?
# Take K_6 (15 edges) + 1 pendant? That has Delta=6!
# Take K_5 (10) + 2 twins u, v adjacent to 3 vertices of K_5? No, u-x and v-y...
# Wait: 6*6 - 14 = 22! Hairy K_6 at D=6 has 15 + 6 = 21. What has 22 at D=6?!
# Take K_6 (15) + 1 vertex w adjacent to... no, hairy K_7 at D=6 is K_7 = 21!
# WAIT A SECOND!
# At D = 6: K_7 has 21 edges! Can a C_8-free graph with Delta = 6 have a strong clique of size 22?!
# YES!! Take K_{4, 4}?? No, K_{4,4} has C_8!
# Take K_{3, 6} -> 18 edges!
# Take K_3 + I_6? Hubs have deg 8 > 6!
# Take a 2-blowup of C_5: (3,3,2,2,2)? Wait: let's check our C_5 blowup output!

for r in results:
    print(f"{r[0]:35s} | {r[1]:35s} | |C| = {r[2]}")
