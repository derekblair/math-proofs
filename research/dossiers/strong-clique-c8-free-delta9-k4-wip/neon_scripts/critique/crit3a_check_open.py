# Neon critique of a plan, not a proof; native review pending
"""Cross-check the OPEN=1 vector at e=10 in crit3a_cell43.py against test_early_r2.py's exact solver
AND compare crit3a_cell43 vs test_early_r2 on the 84-vector sample!"""

import itertools
import random
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
import sys
sys.path.insert(0, "/tmp/k4d9crit")
import crit3a_cell43 as c3

# Find the OPEN vector(s) at e=10
for job in c3.by_e[10]:
    ev, shape, q_idx, q, cq, gi, F, cap, m = job
    st, nd, ec, er2, lr2, fl = c3.solve_vec(q, cq, c3.q_data[q_idx], F, cap, m, c3.up_cache[(F, m)])
    if st != "CLOSED":
        print(f"FOUND NON-CLOSED in crit3a: st={st}, e={ev}, shape={shape}, q={q}, cq={cq}, F_id={gi}, F={sorted(F)}, cap={cap}, m={m}")
        # Now run exact code from /tmp/k4d9/test_early_r2.py!
        # Let's import helper logic cleanly by reading test_early_r2.py lines 1-251 and exec'ing in a dict!
        src = open("/tmp/k4d9/test_early_r2.py").read().split("# Build exact same 84-vector sample")[0]
        ns = {}
        exec(src, ns)
        r_base = ns['gen43_test'](q, list(cq), set(F), list(m), early_r2=False, node_limit=500000)
        r_er2  = ns['gen43_test'](q, list(cq), set(F), list(m), early_r2=True, node_limit=500000)
        print(f"  test_early_r2 (base):     {r_base}")
        print(f"  test_early_r2 (early_r2): {r_er2}")
        # Also check if Q is 2K2-free / strong-clique / SC-cut / has C8!
        G = nx.Graph(); G.add_nodes_from(range(q)); G.add_edges_from(cq)
        print(f"  Q degs={sorted(d for _, d in G.degree())}, connected={nx.is_connected(G)}, blocks={[len(b) for b in nx.biconnected_components(G)]}")
        # Check if Q is 2K2-free!
        E = list(cq)
        adj = {u: set(G.neighbors(u)) for u in range(q)}
        is2k2 = True
        for i in range(len(E)):
            a, b = E[i]
            for j in range(i + 1, len(E)):
                c, d = E[j]
                if len({a, b, c, d}) == 4 and not (c in adj[a] or d in adj[a] or c in adj[b] or d in adj[b]):
                    is2k2 = False
        print(f"  Q is_2K2_free={is2k2}")

# Also cross-check our solve_vec against test_early_r2 on 20 random vectors from open_jobs!
src = open("/tmp/k4d9/test_early_r2.py").read().split("# Build exact same 84-vector sample")[0]
ns = {}
exec(src, ns)
rng = random.Random(123)
sample = rng.sample(c3.open_jobs, 30)
mismatches = 0
for job in sample:
    ev, shape, q_idx, q, cq, gi, F, cap, m = job
    st1, nd1, ec1, er21, lr21, fl1 = c3.solve_vec(q, cq, c3.q_data[q_idx], F, cap, m, c3.up_cache[(F, m)])
    st2, nd2, lv2 = ns['gen43_test'](q, list(cq), set(F), list(m), early_r2=True, node_limit=500000)
    if st1 != st2 or nd1 != nd2:
        mismatches += 1
        if mismatches <= 5:
            print(f"  DIFF: e={ev} sh={shape} F={gi} m={m}: crit3a=({st1},nd={nd1},er2={er21},lr2={lr21},fl={fl1}) vs test_er2=({st2},nd={nd2},lv={lv2})")
print(f"Cross-check 30 random vectors: diffs={mismatches}/30")
