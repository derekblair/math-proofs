# Neon gate-0B work, not a proof; native review pending
"""Gate 0B Section (3):
  1. Independent oracle cross-check against genc8d7 (exp04 counts: 9v=397, 10v=344, 11v=885)
     for BOTH Mode A (hereditary SC-cut) and Mode B (baseline), proving completeness & soundness.
  2. Independent brute-force self-test of EVERY closing rule (SCCyc, 9v tree, SC-cut + all 6 pure-math
     lemmas, (2,5)-QH, Deg9SatEdge + PySAT CEGAR on idx 0/1/9, Hub', attach rules) + tamper rejection.
"""

import copy
import itertools
import random
import subprocess
import time
from collections import Counter, defaultdict
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from pysat.solvers import Cadical195

import gate0b as g0b

GENC8D7 = "/workspace/research/STRC6/k4d10/tools/nauty2_8_9/genc8d7"

def run_genc8d7(n, emin, emax, connected=False, dmax=9):
    cmd = [GENC8D7, "-q", f"-D{dmax}"]
    if connected:
        cmd.append("-c")
    cmd += [str(n), f"{emin}:{emax}"]
    out = subprocess.check_output(cmd, text=True)
    gs = []
    for line in out.splitlines():
        line = line.strip()
        if line:
            gs.append(nx.from_graph6_bytes(line.encode()))
    return gs

def nx_to_adj(G):
    n = G.number_of_nodes()
    adj = [0] * n
    for u, v in G.edges():
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj

def match_banks_to_oracle(n, reps_adj, oracle_gs):
    """Map every rep in reps_adj to its exact index in oracle_gs; return (matched_oracle_indices, spurious_reps)."""
    by_sig = defaultdict(list)
    for idx, og in enumerate(oracle_gs):
        sig = (og.number_of_edges(), tuple(sorted(d for _, d in og.degree())))
        by_sig[sig].append((idx, og))
    matched = {}  # rep_idx -> oracle_idx
    spurious = []
    for ridx, adj in enumerate(reps_adj):
        G = g0b.adj_to_nx(adj)
        sig = (G.number_of_edges(), tuple(sorted(d for _, d in G.degree())))
        hit = None
        for oidx, og in by_sig[sig]:
            if nx.is_isomorphic(G, og):
                hit = oidx
                break
        if hit is not None:
            matched[ridx] = hit
        else:
            spurious.append(ridx)
    return matched, spurious

# ==============================================================================
# PART 1: INDEPENDENT ORACLE CROSS-CHECK AGAINST genc8d7 (exp04)
# ==============================================================================
print("=== PART 1: INDEPENDENT genc8d7 ORACLE CROSS-CHECK ===", flush=True)
t0 = time.time()
orc9 = run_genc8d7(9, 19, 30, connected=False)
orc10 = run_genc8d7(10, 22, 30, connected=False)
orc11 = run_genc8d7(11, 25, 40, connected=False)
orc11_e25_conn = run_genc8d7(11, 25, 25, connected=True)
assert len(orc9) == 397 and len(orc10) == 344 and len(orc11) == 885
print(f"  Oracle loaded: 9v={len(orc9)} ({sum(nx.is_connected(g) for g in orc9)} conn), "
      f"10v={len(orc10)} ({sum(nx.is_connected(g) for g in orc10)} conn), "
      f"11v={len(orc11)} ({sum(nx.is_connected(g) for g in orc11)} conn)", flush=True)

resA, dataA = g0b.run_gate0b_pipeline(D=9, emin9=19, emin10=22, emin11=25, target=43,
                                      use_dense7_in_9v=True, hereditary_sc_prune=True, verbose=False)
resB, dataB = g0b.run_gate0b_pipeline(D=9, emin9=19, emin10=22, emin11=25, target=43,
                                      use_dense7_in_9v=False, hereditary_sc_prune=False, verbose=False)

for mode_name, data in [("Mode A (hereditary SC-cut)", dataA), ("Mode B (baseline)", dataB)]:
    print(f"\n  --- {mode_name} ---", flush=True)
    for n, bank, orc in [(9, data["bank9"], orc9), (10, data["bank10"], orc10), (11, data["bank11"], orc11)]:
        matched, spurious = match_banks_to_oracle(n, bank.reps_adj, orc)
        reached_set = set(matched.values())
        assert len(spurious) == 0, f"{mode_name} {n}v has {len(spurious)} spurious graphs!"
        assert len(reached_set) == len(bank.reps_adj), f"{mode_name} {n}v had duplicate iso reps!"
        unreached = [i for i in range(len(orc)) if i not in reached_set]
        # Verify EVERY unreached oracle graph has either delta>=4 OR SC-cut (in fact check SC-cut on ALL unreached!)
        unreached_d4 = 0
        unreached_sc_ok = 0
        unreached_bad = []
        for oi in unreached:
            g = orc[oi]
            adj = nx_to_adj(g)
            if min(d for _, d in g.degree()) >= 4:
                unreached_d4 += 1
            sc = g0b.generate_sc_cut_cert(n, adj)
            if sc is not None and g0b.verify_sc_cut_cert(n, g0b.adj_to_nat(adj), sc):
                unreached_sc_ok += 1
            else:
                unreached_bad.append(oi)
        assert len(unreached_bad) == 0, f"{mode_name} {n}v MISSED {len(unreached_bad)} non-SC-cut oracle graphs!"
        print(f"    {n}v: reached={len(reached_set):3d}/{len(orc):3d}, spurious=0, "
              f"unreached={len(unreached):3d} (delta>=4: {unreached_d4:3d}, ALL {unreached_sc_ok}/{len(unreached)} verified SC-cut!)", flush=True)

# Verify the exact 3 named 11v e=25 post-(SC+QH) survivors match d7_n11_e25 -c indices {0, 1, 9}!
named_orc_idx = []
for ridx, e, degs, A_nat, d9, hp_ok in dataA["post_sc_qh_survs"]:
    G = g0b.adj_to_nx(g0b.nat_to_adj(11, A_nat))
    hits = [i for i, og in enumerate(orc11_e25_conn) if nx.is_isomorphic(G, og)]
    assert len(hits) == 1
    named_orc_idx.append((hits[0], degs))
named_orc_idx.sort()
print(f"  Exact genc8d7 (-c -D9 11 25:25) indices of the 3 named survivors: {named_orc_idx}", flush=True)
assert [x[0] for x in named_orc_idx] == [0, 1, 9], f"Expected [0, 1, 9], got {named_orc_idx}"

# Also confirm in Mode A that EVERY SINGLE ONE of the 44 SC-cut-surviving 11v oracle graphs was reached!
orc11_sc_surv = [i for i, g in enumerate(orc11) if g0b.generate_sc_cut_cert(11, nx_to_adj(g)) is None]
m11A, _ = match_banks_to_oracle(11, dataA["bank11"].reps_adj, orc11)
assert set(orc11_sc_surv).issubset(set(m11A.values()))
print(f"  ALL {len(orc11_sc_surv)}/{len(orc11_sc_surv)} SC-cut-surviving 11v oracle graphs reached by Mode A (0 missed!)", flush=True)


# ==============================================================================
# PART 2: INDEPENDENT BRUTE-FORCE SELF-TEST OF EVERY CLOSING RULE (0 FAILURES!)
# ==============================================================================
print("\n=== PART 2: BRUTE-FORCE SELF-TEST OF EVERY CLOSING RULE ===", flush=True)
failures = 0

# --- Self-Test 1: SCCyc(9..15) via completely independent PySAT CEGAR (+ L=7 positive control + tamper test) ---
def pysat_sccyc_check(L):
    """Independent SAT + CEGAR C8-forbid check: does there exist a C8-free graph on L vertices
    containing cycle 0-1-...-(L-1)-0 whose cycle edges form a strong clique?"""
    cyc = {tuple(sorted((i, (i + 1) % L))) for i in range(L)}
    noncyc = [(u, v) for u in range(L) for v in range(u + 1, L) if (u, v) not in cyc]
    vmap = {e: i + 1 for i, e in enumerate(noncyc)}
    sol = Cadical195()
    # Strong-clique clauses on disjoint cycle edges
    for i in range(L):
        a, b = i, (i + 1) % L
        for j in range(i + 2, L):
            c, d = j, (j + 1) % L
            if len({a, b, c, d}) < 4:
                continue
            ps = [tuple(sorted((p, q))) for p in (a, b) for q in (c, d)]
            if any(p in cyc for p in ps):
                continue
            sol.add_clause([vmap[p] for p in ps])
    # CEGAR loop: forbid any C8 found in model
    while sol.solve():
        mod = set(sol.get_model())
        adj = [0] * L
        for u, v in cyc:
            adj[u] |= 1 << v; adj[v] |= 1 << u
        for e, vid in vmap.items():
            if vid in mod:
                adj[e[0]] |= 1 << e[1]; adj[e[1]] |= 1 << e[0]
        c8 = g0b.find_c8_in_graph(L, adj)
        if c8 is None:
            sol.delete()
            return "SAT"
        # Forbid non-cycle edges of c8
        c8_edges = [tuple(sorted((c8[i], c8[(i + 1) % 8]))) for i in range(8)]
        sol.add_clause([-vmap[e] for e in c8_edges if e in vmap])
    sol.delete()
    return "UNSAT"

assert pysat_sccyc_check(7) == "SAT", "Positive control C7 must be SAT!"
for L in range(9, 16):
    r = pysat_sccyc_check(L)
    assert r == "UNSAT", f"SCCyc({L}) independent SAT returned {r}!"
# Tamper test on SCCyc(9)
t9, _ = g0b.generate_sccyc_cert(9)
assert g0b.verify_sccyc_cert(9, t9)
# Corrupt first forb witness
assert t9[0] == "forb"
bad_t9_1 = ("forb", [0, 1, 2, 3, 4, 5, 6, 7], t9[2])
assert not g0b.verify_sccyc_cert(9, bad_t9_1), "Tamper test 1 (bad C8) was not rejected!"
bad_t9_2 = ("contra", 0)
assert not g0b.verify_sccyc_cert(9, bad_t9_2), "Tamper test 2 (false contra) was not rejected!"
print("  [PASS] Rule 1 (SCCyc 9..15): 7/7 independent PySAT UNSAT, L=7 SAT positive control, 2/2 tamper tests rejected", flush=True)


# --- Self-Test 2: 9v Base Tree normalization & soundness on 2,000 random graphs + tamper tests ---
def normalize_9v(adj):
    """Exact mirror of K4D10Z.Norm: pick v0 max deg, v1 max deg in N(v0), sort 6 cells by deg descending."""
    degs = [adj[v].bit_count() for v in range(9)]
    v0 = max(range(9), key=lambda v: (degs[v], -v))
    n0 = [v for v in range(9) if (adj[v0] >> v) & 1]
    assert n0
    v1 = max(n0, key=lambda v: (degs[v], -v))
    n0s = set(n0)
    n1s = {v for v in range(9) if (adj[v1] >> v) & 1}
    c2 = sorted([v for v in n0s & n1s if v not in (v0, v1)], key=lambda v: -degs[v])
    c3 = sorted([v for v in n0s - n1s if v not in (v0, v1)], key=lambda v: -degs[v])
    c4 = sorted([v for v in n1s - n0s if v not in (v0, v1)], key=lambda v: -degs[v])
    c5 = sorted([v for v in range(9) if v not in n0s and v not in n1s and v not in (v0, v1)], key=lambda v: -degs[v])
    order = [v0, v1] + c2 + c3 + c4 + c5
    inv = {v: i for i, v in enumerate(order)}
    nadj = [0] * 9
    for u in range(9):
        for v in range(9):
            if (adj[u] >> v) & 1:
                nadj[inv[u]] |= 1 << inv[v]
    return (len(n0), len(c2), len(c4)), g0b.adj_to_nat(nadj), nadj

root_trees_9, lab_survs_9, _, _, _ = g0b.generate_9v_base_tree(emin=19, use_dense7=True, order_mode="lex")
tree_by_root = {r: t for r, t in root_trees_9}
rng = random.Random(2026)

def follow_9v_tree(root, A_true):
    """Follow tree deterministically according to true graph A_true; return final leaf tag."""
    node = tree_by_root[root]
    while True:
        tag = node[0]
        if tag == "forb":
            _, c, child = node
            if g0b.verify_full_c8(9, A_true, c):
                return ("closed_by_c8", c)
            node = child
        elif tag == "split":
            _, a, b, t1, t2 = node
            node = t1 if g0b.nat_has(A_true, a, b) else t2
        else:
            return node

# Test ALL 397 oracle 9v graphs (random relabellings x 3 = 1,191 tests) + 1,000 random 9v graphs!
n_good_tested = 0; n_bad_tested = 0
for og in orc9:
    base_adj = nx_to_adj(og)
    for _ in range(3):
        perm = list(range(9)); rng.shuffle(perm)
        radj = [0] * 9
        for u in range(9):
            for v in range(9):
                if (base_adj[u] >> v) & 1:
                    radj[perm[u]] |= 1 << perm[v]
        root, A_norm, _ = normalize_9v(radj)
        leaf = follow_9v_tree(root, A_norm)
        assert leaf[0] == "surv" and lab_survs_9[leaf[1]][1] == A_norm, f"False closure on real 9v graph! leaf={leaf}"
        n_good_tested += 1

for _ in range(1000):
    e_cnt = rng.randint(15, 28)
    edges = rng.sample([(i, j) for i in range(9) for j in range(i + 1, 9)], e_cnt)
    adj = [0] * 9
    for u, v in edges: adj[u] |= 1 << v; adj[v] |= 1 << u
    root, A_norm, nadj = normalize_9v(adj)
    leaf = follow_9v_tree(root, A_norm)
    is_c8free = (g0b.find_c8_in_graph(9, nadj) is None)
    is_dfree = (g0b.find_dense7(9, nadj) is None)
    if e_cnt >= 19 and is_c8free and is_dfree:
        assert leaf[0] == "surv" and lab_survs_9[leaf[1]][1] == A_norm
        n_good_tested += 1
    else:
        assert leaf[0] != "surv", f"Invalid graph survived 9v tree! e={e_cnt}, c8f={is_c8free}, df={is_dfree}"
        n_bad_tested += 1

# Tamper tests on 9v tree verifier
bad_trees = copy.deepcopy(root_trees_9)
# Find a root with a dense7 leaf or deg leaf and tamper with it
tampered = 0
for i, (r, t) in enumerate(bad_trees):
    if r == (8, 0, 0):  # trivial root with deg/sum
        bad_trees[i] = (r, ("deg", 0, 1))
        ok, _ = g0b.verify_9v_base_tree(bad_trees, lab_survs_9, emin=19)
        assert not ok, "Tampered 9v deg leaf was accepted!"
        tampered += 1
        bad_trees[i] = (r, ("dense7", [0, 1, 2, 3, 4, 5, 6]))
        ok, _ = g0b.verify_9v_base_tree(bad_trees, lab_survs_9, emin=19)
        assert not ok, "Tampered 9v dense7 leaf was accepted!"
        tampered += 1
        bad_trees[i] = root_trees_9[i]
        break
assert tampered == 2
print(f"  [PASS] Rule 2 (9v NO-QH tree + dense7): {n_good_tested} valid graphs survived (0 false closures), "
      f"{n_bad_tested} invalid graphs closed, {tampered}/2 tamper tests rejected", flush=True)


# --- Self-Test 3: Brute-force SC-cut verification on ALL emitted SC-cut certificates + ALL 6 pure-math lemmas ---
def brute_force_verify_sc_cut(n, adj, cert):
    """Completely independent brute-force soundness check of SC-cut certificate:
      1. A' and B' disjoint, non-empty, no isolated vertices in H[A'] / H[B'].
      2. Brute-force tau(H[A']) >= 2 and tau(H[B']) >= 2.
      3. For EVERY pair of vertex-disjoint cross edges a1~b1, a2~b2 (all |A'|(|A'|-1)|B'|(|B'|-1)/2 matchings!),
         explicitly verify there is a REAL 8-cycle in H[A' u B'] u {a1~b1, a2~b2}!"""
    Av = cert["A"]; Bv = cert["B"]
    assert Av and Bv and len(set(Av)) == len(Av) and len(set(Bv)) == len(Bv)
    assert not (set(Av) & set(Bv))
    # Build induced subgraphs directly
    def check_side(vs):
        vm = sum(1 << v for v in vs)
        edges = [(u, v) for i, u in enumerate(vs) for v in vs[i + 1:] if (adj[u] >> v) & 1]
        assert edges
        for v in vs:
            assert (adj[v] & vm) != 0, "isolated vertex in SC-cut side"
            assert any(v != a and v != b for a, b in edges), "tau < 2 in SC-cut side!"
        # Precompute ALL exact path lengths 2..6 between every pair in vs
        pl = defaultdict(set)
        for s in vs:
            st = [(s, 1 << s, 1)]
            while st:
                x, mk, d = st.pop()
                if d >= 2 and s < x:
                    pl[(s, x)].add(d)
                if d == 6: continue
                rem = adj[x] & vm & ~mk
                while rem:
                    lsb = rem & -rem; y = lsb.bit_length() - 1; rem ^= lsb
                    st.append((y, mk | lsb, d + 1))
        return pl
    plA = check_side(Av)
    plB = check_side(Bv)
    matchings = 0
    for i, a1 in enumerate(Av):
        for a2 in Av[i + 1:]:
            kAs = plA[(a1, a2) if a1 < a2 else (a2, a1)]
            for j, b1 in enumerate(Bv):
                for b2 in Bv[j + 1:]:
                    kBs = plB[(b1, b2) if b1 < b2 else (b2, b1)]
                    # Both orientations of cross 2-matching yield the same pair {a1,a2} and {b1,b2}
                    assert any((8 - k) in kBs for k in kAs), f"No C8 for cross-matching ({a1},{b1}),({a2},{b2})!"
                    matchings += 2
    return matchings

sc_checked = 0; tot_matchings = 0
for ridx, cert in dataA["sc9_certs"].items():
    tot_matchings += brute_force_verify_sc_cut(9, dataA["bank9"].reps_adj[ridx], cert); sc_checked += 1
for ridx, cert in dataA["sc10_certs"].items():
    tot_matchings += brute_force_verify_sc_cut(10, dataA["bank10"].reps_adj[ridx], cert); sc_checked += 1
for ridx, cl in dataA["close11"].items():
    if cl[0] == "sc_cut":
        tot_matchings += brute_force_verify_sc_cut(11, dataA["bank11"].reps_adj[ridx], cl[1]); sc_checked += 1
# Also test Mode B's 618 11v SC-cut certs!
for ridx, cl in dataB["close11"].items():
    if cl[0] == "sc_cut":
        tot_matchings += brute_force_verify_sc_cut(11, dataB["bank11"].reps_adj[ridx], cl[1]); sc_checked += 1

# Negative & tamper tests on SC-cut
K3K3_adj = [0b110, 0b101, 0b011, 0b110000, 0b101000, 0b011000]
assert g0b.generate_sc_cut_cert(6, K3K3_adj) is None, "K3+K3 falsely killed by SC-cut!"
sample_sc_ridx = next(iter(dataA["sc9_certs"]))
bad_sc = copy.deepcopy(dataA["sc9_certs"][sample_sc_ridx])
bad_sc["B"].append(bad_sc["A"][0])  # overlap A and B
assert not g0b.verify_sc_cut_cert(9, dataA["bank9"].reps_nat[sample_sc_ridx], bad_sc), "Overlapping SC-cut accepted!"

# Brute-force verify ALL 6 pure-math lemmas from Section 1.2-1.3 over graph_atlas_g()!
atlas_n = {n: [g for g in graph_atlas_g() if g.number_of_nodes() == n] for n in (4, 5, 6, 7)}
def has_all_pairs_lens(G, allowed_ks):
    n = G.number_of_nodes(); adj = nx_to_adj(G)
    for u in range(n):
        for v in range(u + 1, n):
            ok = False
            st = [(u, 1 << u, 1)]
            while st:
                x, mk, d = st.pop()
                if d in allowed_ks and x == v:
                    ok = True; break
                if d >= max(allowed_ks): continue
                rem = adj[x] & ~mk
                while rem:
                    lsb = rem & -rem; y = lsb.bit_length() - 1; rem ^= lsb
                    st.append((y, mk | lsb, d + 1))
            if not ok:
                return False
    return True

# 3a. DeltaLe3 building blocks:
g4_d3 = [g for g in atlas_n[4] if min(d for _, d in g.degree()) >= 3]
g5_d3 = [g for g in atlas_n[5] if min(d for _, d in g.degree()) >= 3]
g6_d3 = [g for g in atlas_n[6] if min(d for _, d in g.degree()) >= 3]
g6_d4 = [g for g in atlas_n[6] if min(d for _, d in g.degree()) >= 4]
assert all(has_all_pairs_lens(g, {2}) and has_all_pairs_lens(g, {3}) and has_all_pairs_lens(g, {4}) for g in g4_d3)
assert all(has_all_pairs_lens(g, {4}) for g in g5_d3)
assert all(has_all_pairs_lens(g, {4, 5, 6}) for g in g6_d3)
assert all(has_all_pairs_lens(g, {4}) for g in g6_d4)
# 3b. (1,6) [3,3]: all 7v e=17 have all-pairs P4
g7_17 = [g for g in atlas_n[7] if g.number_of_edges() == 17]
assert len(g7_17) == 10 and all(has_all_pairs_lens(g, {4}) for g in g7_17)
# 3c. (1,6) 12v 7+6: all 6v e>=12 have all-pairs P3, and K5, K5-e have all-pairs P5
g6_12 = [g for g in atlas_n[6] if g.number_of_edges() >= 12]
g5_9 = [g for g in atlas_n[5] if g.number_of_edges() >= 9]
assert all(has_all_pairs_lens(g, {3}) for g in g6_12)
assert all(has_all_pairs_lens(g, {5}) for g in g5_9)
# 3d. (1,6) 13v 8+6: all 7v e>=15, delta>=3 have all-pairs P3 or P4
g7_15_d3 = [g for g in atlas_n[7] if g.number_of_edges() >= 15 and min(d for _, d in g.degree()) >= 3]
assert all(has_all_pairs_lens(g, {3, 4}) for g in g7_15_d3)
# 3e. (1,6) 13v 7+7: 6v e>=13 have all-pairs P3, P4, P5; 6v e>=11 delta>=3 have all-pairs P3 or P4
g6_13 = [g for g in atlas_n[6] if g.number_of_edges() >= 13]
g6_11_d3 = [g for g in atlas_n[6] if g.number_of_edges() >= 11 and min(d for _, d in g.degree()) >= 3]
assert all(has_all_pairs_lens(g, {3}) and has_all_pairs_lens(g, {4}) and has_all_pairs_lens(g, {5}) for g in g6_13)
assert all(has_all_pairs_lens(g, {3, 4}) for g in g6_11_d3)
# 3f. (2,5) [3,2]: 5v e>=8 have all-pairs P3 and P4; 7v e in 15..17 2-core + 5v e in 8..10 (sum>=25) all SC-cut!
g5_8 = [g for g in atlas_n[5] if g.number_of_edges() >= 8]
assert all(has_all_pairs_lens(g, {3}) and has_all_pairs_lens(g, {4}) for g in g5_8)
g7_15_17 = [g for g in atlas_n[7] if 15 <= g.number_of_edges() <= 17]
n32 = 0
for g7 in g7_15_17:
    for g5 in g5_8:
        if g7.number_of_edges() + g5.number_of_edges() < 25: continue
        # Construct disjoint union on 12v and verify SC-cut!
        H = nx.disjoint_union(g7, g5)
        adj = nx_to_adj(H)
        # 2-core of g7 (verts 0..6) vs g5 (verts 7..11)
        vs = set(range(7))
        while True:
            rem = [v for v in vs if sum(1 for u in vs if (adj[v] >> u) & 1) < 2]
            if not rem: break
            for v in rem: vs.remove(v)
        cert = g0b._try_sc_cut_pair(adj, sorted(vs), list(range(7, 12)))
        assert cert is not None and g0b.verify_sc_cut_cert(12, g0b.adj_to_nat(adj), cert)
        n32 += 1
print(f"  [PASS] Rule 3 (SC-cut + 6 pure-math lemmas): {sc_checked} SC-cut certs ({tot_matchings:,} cross 2-matchings!) "
      f"brute-force confirmed C8; ALL 6 pure-math lemmas ({len(g4_d3)}+{len(g5_d3)}+{len(g6_d3)}+{len(g7_17)}+{len(g6_12)}+{len(g7_15_d3)}+{len(g6_11_d3)}+{n32} checks) 0 failures; K3+K3 negative & tamper OK", flush=True)


# --- Self-Test 4: Brute-force (2,5)-QH over ALL 2^n subsets ---
def brute_force_qh25(n, adj):
    """Independent brute-force computation of exact P7/P6 pairs, exact max P7-free size, and exact existence of AdmS."""
    p7 = [0] * n; p6 = [0] * n
    for s in range(n):
        st = [(s, 1 << s, 1)]
        while st:
            x, mk, d = st.pop()
            if d == 6: p6[s] |= 1 << x
            if d == 7: p7[s] |= 1 << x; continue
            rem = adj[x] & ~mk
            while rem:
                lsb = rem & -rem; y = lsb.bit_length() - 1; rem ^= lsb
                st.append((y, mk | lsb, d + 1))
    # Exhaustive 2^n loop
    free = []
    for mk in range(1 << n):
        ok = True
        for v in range(n):
            if ((mk >> v) & 1) and (p7[v] & mk):
                ok = False; break
        if ok:
            free.append(mk)
    amax = max(mk.bit_count() for mk in free)
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if (adj[i] >> j) & 1]
    adm_pairs = []
    for S in free:
        nb6 = 0
        for v in range(n):
            if (S >> v) & 1: nb6 |= p6[v]
        for T in free:
            if T & nb6: continue
            U = S | T
            if all(((U >> a) & 1) or ((U >> b) & 1) for a, b in edges):
                adm_pairs.append((S, T))
                if len(adm_pairs) >= 1:
                    break
        if adm_pairs:
            break
    return amax, adm_pairs, p7, p6

qh_tested = 0
# Test 10v e=25
for ridx, cl in dataA["close10_e25"].items():
    adj = dataA["bank10"].reps_adj[ridx]
    amax, adms, _, _ = brute_force_qh25(10, adj)
    assert len(adms) == 0 and 2 * amax < 18
    qh_tested += 1
# Test ALL 41 QH-closed 11v graphs
for ridx, cl in dataA["close11"].items():
    if cl[0] in ("qh25", "deg9_sat_also_qh"):
        adj = dataA["bank11"].reps_adj[ridx]
        e = g0b.adj_edge_count(adj)
        min_need = 43 - (0 if e <= 25 else 1) - e
        amax, adms, _, _ = brute_force_qh25(11, adj)
        assert len(adms) == 0 and 2 * amax < min_need, f"Brute-force QH mismatch on 11v rep {ridx}!"
        qh_tested += 1
# Negative test: confirm the 3 named survivors HAVE real admissible pairs!
for ridx, e, degs, A_nat, _, _ in dataA["post_sc_qh_survs"]:
    adj = g0b.nat_to_adj(11, A_nat)
    amax, adms, _, _ = brute_force_qh25(11, adj)
    assert len(adms) >= 1, f"Named survivor {ridx} had no admissible pair!"
    assert g0b.generate_qh25_cert(11, adj) is None
# Tamper test on QH25
sample_qh_ridx = next(r for r, cl in dataA["close11"].items() if cl[0] == "qh25")
bad_qh = copy.deepcopy(dataA["close11"][sample_qh_ridx][1])
bad_qh["a"] = 9  # too large: 2*9 >= 18
assert not g0b.verify_qh25_cert(11, dataA["bank11"].reps_nat[sample_qh_ridx], bad_qh)
bad_qh2 = copy.deepcopy(dataA["close11"][sample_qh_ridx][1])
bad_qh2["w7"] = []
assert not g0b.verify_qh25_cert(11, dataA["bank11"].reps_nat[sample_qh_ridx], bad_qh2)
print(f"  [PASS] Rule 4 ((2,5)-QH): {qh_tested} graphs brute-force verified over 2^n subsets (0 false closures), "
      f"3/3 named survivors confirmed to have AdmS, 2/2 tamper tests rejected", flush=True)


# --- Self-Test 5: Brute-force Deg9SatEdge + Hub' + Independent PySAT CEGAR on idx 0, 1, 9 ---
d9_tested = 0
for ridx, cl in list(dataA["close10_e25"].items()) + list(dataA["close11"].items()):
    if cl[0] in ("deg9_sat+qh25", "deg9_sat_also_qh", "named_surv_deg9_sat"):
        n = 10 if cl[0] == "deg9_sat+qh25" else 11
        bank = dataA["bank10"] if n == 10 else dataA["bank11"]
        adj = bank.reps_adj[ridx]
        cert = cl[1]
        h0, h1, s9, a_sat = cert["h0"], cert["h1"], cert["S9"], cert["a_sat"]
        assert adj[h0].bit_count() == 9 and adj[h1].bit_count() == 9 and ((adj[h0] >> h1) & 1)
        assert all(adj[v].bit_count() == 9 for v in s9)
        # Brute-force over ALL 2^|V \ S9| subsets!
        _, _, p7, _ = brute_force_qh25(n, adj)
        rem = [v for v in range(n) if v not in s9]
        max_pf = 0
        for mk_i in range(1 << len(rem)):
            mk = 0
            for bi, v in enumerate(rem):
                if (mk_i >> bi) & 1: mk |= 1 << v
            if all(not (((mk >> v) & 1) and (p7[v] & mk)) for v in rem):
                if mk.bit_count() > max_pf:
                    max_pf = mk.bit_count()
        e = g0b.adj_edge_count(adj)
        min_need = 43 - (0 if e <= 25 else 1) - e
        assert max_pf <= a_sat and 2 * a_sat < min_need
        d9_tested += 1

# Tamper test on Deg9SatEdge
sample_d9_ridx = dataA["post_sc_qh_survs"][0][0]
bad_d9 = copy.deepcopy(dataA["close11"][sample_d9_ridx][1])
bad_d9["S9"].append(0)  # add non-deg-9 vertex (find one with deg < 9)
adj_s = dataA["bank11"].reps_adj[sample_d9_ridx]
non9 = next(v for v in range(11) if adj_s[v].bit_count() < 9)
bad_d9["S9"] = list(set(bad_d9["S9"]) | {non9})
assert not g0b.verify_deg9_sat_cert(11, dataA["bank11"].reps_nat[sample_d9_ridx], bad_d9)

# Brute-force Hub' inspection on idx 0, 1, 9 (all 2^11 subsets & all admissible pairs!)
print("  Detailed brute-force Hub' & Deg9SatEdge check on the 3 named 11v e=25 survivors:", flush=True)
for ridx, e, degs, A_nat, d9, _ in dataA["post_sc_qh_survs"]:
    adj = g0b.nat_to_adj(11, A_nat)
    G = g0b.adj_to_nx(adj)
    oi = next(i for i, og in enumerate(orc11_e25_conn) if nx.is_isomorphic(G, og))
    edges = list(G.edges())
    tau = next(k for k in range(1, 12) if any(all(a in S or b in S for a, b in edges) for S in itertools.combinations(range(11), k)))
    # Brute-force ALL admissible pairs (S, T)
    _, _, p7, p6 = brute_force_qh25(11, adj)
    free = [mk for mk in range(1 << 11) if all(not (((mk >> v) & 1) and (p7[v] & mk)) for v in range(11))]
    all_adms = []
    for S in free:
        nb6 = 0
        for v in range(11):
            if (S >> v) & 1: nb6 |= p6[v]
        for T in free:
            if T & nb6: continue
            U = S | T
            if all(((U >> a) & 1) or ((U >> b) & 1) for a, b in edges):
                all_adms.append((S, T))
    hub_ok_list = []
    for h in range(11):
        dh = adj[h].bit_count()
        if dh < 8: continue
        max_miss = max(mk.bit_count() for mk in free if not ((mk >> h) & 1))
        f1 = (max_miss < dh)
        f2 = all((((S | T) >> h) & 1) != 0 for S, T in all_adms)
        if f1 and f2:
            hub_ok_list.append((h, dh, max_miss))
    print(f"    orc_idx={oi}: degs={degs}, tau={tau}, |AdmS|={len(all_adms)}, "
          f"Deg9Sat(S9={len(d9['S9'])}, w7={len(d9['w7'])}, a_sat={d9['a_sat']}), "
          f"single-hub Hub'(h,deg,max_miss)={hub_ok_list}", flush=True)

# Independent PySAT CEGAR check on idx 0, 1, 9: NO (2,5) strong clique with |C| >= 43 (W=8, non-C bridges allowed!)
def pysat_25_survivor_unsat(adj11, gu_edge, W_sz=8):
    """Test whether Q=adj11 (verts 0..10), U={11,12}, W={13..13+W_sz-1} can host a C8-free graph G
    with Delta(G) <= 9 and strong clique C >= 43 (all 25 edges of Q in C, plus C-edges from U)."""
    N = 13 + W_sz
    sol = Cadical195()
    # Variables: g_e for all non-Q pairs; c_e for U-pairs and U-(Q u W) pairs
    gvar = {}
    cvar = {}
    nxt = 1
    def newv():
        nonlocal nxt; v = nxt; nxt += 1; return v
    # Fixed Q edges (all in C and G); Q non-edges can be in G (non-C bridges!)
    q_edges = set()
    for i in range(11):
        for j in range(i + 1, 11):
            if (adj11[i] >> j) & 1:
                q_edges.add((i, j))
    for i in range(N):
        for j in range(i + 1, N):
            gvar[(i, j)] = newv()
            if (i, j) in q_edges:
                sol.add_clause([gvar[(i, j)]])
    # U = {11, 12}: gu_edge decides G-adjacency (11,12)
    if gu_edge:
        sol.add_clause([gvar[(11, 12)]])
    else:
        sol.add_clause([-gvar[(11, 12)]])
    # C-edges from U to Q u W: c(u, v) => g(u, v)
    c_ext = []
    for u in (11, 12):
        for v in list(range(11)) + list(range(13, N)):
            e = (min(u, v), max(u, v))
            cv = newv()
            cvar[e] = cv
            c_ext.append(cv)
            sol.add_clause([-cv, gvar[e]])
    # Degree <= 9 on EVERY vertex (using sequential counter cardinality encoding!)
    def at_most_k(lits, k):
        m = len(lits)
        if k >= m: return
        if k == 0:
            for l in lits: sol.add_clause([-l])
            return
        # Sinz sequential counter
        s = [[newv() for _ in range(k)] for _ in range(m)]
        sol.add_clause([-lits[0], s[0][0]])
        for j in range(1, k): sol.add_clause([-s[0][j]])
        for i in range(1, m):
            sol.add_clause([-lits[i], s[i][0]])
            sol.add_clause([-s[i - 1][0], s[i][0]])
            for j in range(1, k):
                sol.add_clause([-lits[i], -s[i - 1][j - 1], s[i][j]])
                sol.add_clause([-s[i - 1][j], s[i][j]])
            sol.add_clause([-lits[i], -s[i - 1][k - 1]])
    def at_least_k(lits, k):
        at_most_k([-l for l in lits], len(lits) - k)

    for v in range(N):
        inc = [gvar[(min(v, u), max(v, u))] for u in range(N) if u != v]
        at_most_k(inc, 9)
    # Need |C| >= 43 => sum c_ext >= 43 - 25 - (1 if gu_edge else 0)
    need_ext = 18 - (1 if gu_edge else 0)
    at_least_k(c_ext, need_ext)
    # Strong-clique clauses: every c_ext edge (u, v) vs every disjoint q_edge (a, b)
    for (u, v), cv in cvar.items():
        for a, b in q_edges:
            if len({u, v, a, b}) < 4: continue
            cross = [gvar[(min(p, q), max(p, q))] for p in (u, v) for q in (a, b)]
            sol.add_clause([-cv] + cross)
    # CEGAR C8 loop
    while sol.solve():
        mod = set(sol.get_model())
        adj = [0] * N
        for (i, j), vid in gvar.items():
            if vid in mod:
                adj[i] |= 1 << j; adj[j] |= 1 << i
        c8 = g0b.find_c8_in_graph(N, adj)
        if c8 is None:
            sol.delete(); return "SAT"
        c8_es = [tuple(sorted((c8[i], c8[(i + 1) % 8]))) for i in range(8)]
        sol.add_clause([-gvar[e] for e in c8_es if e not in q_edges])
    sol.delete()
    return "UNSAT"

cegar_ok = 0
for ridx, e, degs, A_nat, _, _ in dataA["post_sc_qh_survs"]:
    adj11 = g0b.nat_to_adj(11, A_nat)
    for gu in (False, True):
        st = pysat_25_survivor_unsat(adj11, gu, W_sz=8)
        assert st == "UNSAT", f"CEGAR found SAT on survivor {ridx}, gu={gu}!"
        cegar_ok += 1
print(f"  [PASS] Rule 5 (Deg9SatEdge + Hub'): {d9_tested} Deg9SatEdge certs brute-force verified over 2^|V\\S9|, "
      f"tamper rejected, {cegar_ok}/6 independent PySAT CEGAR (W=8, non-C bridges allowed) UNSAT!", flush=True)


# --- Self-Test 6: Attachment rules (deg_gt, c8, dense7, iso) tamper rejection ---
p10 = [dataA["bank10"].reps_nat[i] for i in dataA["viable10_indices"]]
c10_11 = dataA["certs_10_11"]
bad_att = list(c10_11)
# Tamper one c8, one deg_gt, one dense7, one iso!
t_cnt = 0
for target_tag, mut in [
    ("c8", lambda c: ("c8", [0, 1, 2, 3, 4, 5, 6, 0])),
    ("deg_gt", lambda c: ("deg_gt", 10)),  # new vertex has deg <= 3!
    ("dense7", lambda c: ("dense7", [0, 1, 2, 3, 4, 5, 5])),
    ("iso", lambda c: ("iso", c[1], [0] * 11)),
]:
    idx_f = next(i for i, (_, _, cert) in enumerate(c10_11) if cert[0] == target_tag)
    orig = bad_att[idx_f]
    bad_att[idx_f] = (orig[0], orig[1], mut(orig[2]))
    ok, _ = g0b.verify_attach_step(10, p10, 25, bad_att, dataA["bank11"].reps_nat, D=9)
    assert not ok, f"Tampered attachment tag {target_tag} was accepted!"
    bad_att[idx_f] = orig
    t_cnt += 1
print(f"  [PASS] Rule 6 (attachment deg_gt/c8/dense7/iso): {t_cnt}/4 tamper tests rejected", flush=True)

print(f"\nALL ORACLE CROSS-CHECKS AND BRUTE-FORCE SELF-TESTS PASSED WITH 0 FAILURES ({time.time() - t0:.2f}s)!", flush=True)
