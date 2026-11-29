import sys, itertools
sys.dont_write_bytecode = True
sys.path.insert(0, '/workspace/research/STRC6')
import cegar_d4 as cg
from pysat.solvers import Solver

# Verify exact ex(n, {C6, K5-2K2, K5-P3}) for n = 6, 7, 8, 9 with deg <= 7!
# Note: K5-2K2 has 8 edges, K5-P3 has 8 edges, so forbidding ALL 5-vertex subgraphs with >= 8 edges
# (i.e., at most 7 edges in any 5-subset!) is ALREADY proved sound by Extended Lemma R3!
# Even stronger: forbidding all 6 graphs with surv_ext_edge_pairs==0 (which means every 5-subset with >= 7 edges
# must be one of ONLY 2 graphs: K2 v bar(K3) [degs 2,2,2,4,4] or K4+pendant [degs 1,3,3,3,4], and NO 5-subset has >= 8 edges!).
# Let's test just forbidding: C6 AND any 5-subset with >= 8 edges (a tiny 1-line lemma!), plus optionally the 2 forbidden 7-edge graphs!

def find_bad5(adj_set, n, forbid_7_bad=True, limit=50):
    bad = []
    for sub in itertools.combinations(range(n), 5):
        es = [(u, v) for u, v in itertools.combinations(sub, 2) if v in adj_set[u]]
        m = len(es)
        if m >= 8:
            bad.append(es[:8])
        elif forbid_7_bad and m == 7:
            # Check degree sequence inside sub
            degs = sorted(sum(1 for w in sub if w in adj_set[u]) for u in sub)
            if degs not in ([2, 2, 2, 4, 4], [1, 3, 3, 3, 4]):
                bad.append(es)
        if len(bad) >= limit:
            break
    return bad

def test_ex_r3(n, m_target, max_deg=7, forbid_7_bad=True, timeout_iters=300):
    def ev(u, v): return (u * n + v + 1) if u < v else (v * n + u + 1)
    edges = [(u, v) for u in range(n) for v in range(u + 1, n)]
    cl = []
    top = n * n + 1
    c, top = cg.at_least_seq([ev(u, v) for u, v in edges], m_target, top)
    cl.extend(c)
    for u in range(n):
        lits = [ev(u, v) for v in range(n) if v != u]
        c, top = cg.at_most_seq(lits, max_deg, top)
        cl.extend(c)
    # Vertex degree ordering symmetry breaking: deg(0) >= deg(1) >= ...? No, lex on rows isn't sound alone,
    # Wait: just fix vertex 0 to have max degree? Keep it simple: n<=9 is fast with R3 cuts!
    cuts = 0; it = 0
    with Solver(name="cadical195", bootstrap_with=cl) as s:
        while it < timeout_iters:
            it += 1
            if not s.solve():
                return "UNSAT", it, cuts, None
            pos = {l for l in s.get_model() if l > 0}
            adj = [set() for _ in range(n)]
            es = []
            for u, v in edges:
                if ev(u, v) in pos:
                    adj[u].add(v); adj[v].add(u); es.append((u, v))
            cy = cg.find_c6_cycles([sorted(a) for a in adj], n, limit=50)
            b5 = find_bad5(adj, n, forbid_7_bad=forbid_7_bad, limit=50)
            if not cy and not b5:
                return "SAT", it, cuts, es
            for cyc in cy:
                s.add_clause([-ev(cyc[k], cyc[(k+1)%6]) for k in range(6)]); cuts += 1
            for bes in b5:
                s.add_clause([-ev(u, v) for u, v in bes]); cuts += 1
    return "CAP", it, cuts, None

print("=== Exact max |E(C0)| for C6-free + Extended-R3-free (no forbidden 5-vertex subgraphs) ===")
for n, m_list in [(6, [9, 10]), (7, [11, 12]), (8, [14, 15]), (9, [17, 18, 19])]:
    for m in m_list:
        st, it, cuts, es = test_ex_r3(n, m, max_deg=7, forbid_7_bad=True, timeout_iters=200)
        print(f"  n={n} m={m} (D<=7, C6+ExtR3 free): {st} (iters={it}, cuts={cuts})")
        if st == "UNSAT": break
