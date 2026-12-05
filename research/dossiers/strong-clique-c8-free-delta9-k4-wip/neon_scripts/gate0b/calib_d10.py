# Neon gate-0B work, not a proof; native review pending
"""Gate 0B Section (4): Calibration on Delta = 10:
  1. (2,5) unique K6.K6 (K4D10M.LadU.k6k6, 11v e>=30): verify 9v e>=24 (and e>=23) NO-QH WITH-dense7
     tree gives 0 survivors (list-free proof of U(9) <= 22!), cross-checked vs genc8d7 -D10, leaving
     uniquely K6.K6 via 6+6 cut-split; verify SC-cut directly kills K6.K6.
  2. Full 9v->10v->11v Gate 0B pipeline calibration at D=10 on (9v e>=21 -> 10v e>=24 -> 11v e>=27),
     cross-checked against genc8d7 -D10.
  3. (1,6) cor13_edges (K4D10M.LadE.cor13_edges, U(13) <= 36 < 40): exact ladder recurrence verification
     matching K4D10M.Ladder.P(1..13) and sharpened U_sc,10(13).
"""

import subprocess
import time
from collections import Counter
import networkx as nx

import gate0b as g0b

GENC8D7 = "/workspace/research/STRC6/k4d10/tools/nauty2_8_9/genc8d7"

def run_genc8d7(n, emin, emax, connected=False, dmax=10):
    cmd = [GENC8D7, "-q", f"-D{dmax}"]
    if connected:
        cmd.append("-c")
    cmd += [str(n), f"{emin}:{emax}"]
    out = subprocess.check_output(cmd, text=True)
    return [nx.from_graph6_bytes(l.strip().encode()) for l in out.splitlines() if l.strip()]

def nx_to_adj(G):
    n = G.number_of_nodes()
    adj = [0] * n
    for u, v in G.edges():
        adj[u] |= 1 << v; adj[v] |= 1 << u
    return adj

t0 = time.time()
print("=== 1. CALIBRATION (2,5) AT DELTA = 10: LadU.k6k6 (11v e >= 30) ===", flush=True)
for emin9 in (24, 23):
    rt, lsurv, st, w, mods = g0b.generate_9v_base_tree(emin=emin9, use_dense7=True, order_mode="lex")
    ok, vinfo = g0b.verify_9v_base_tree(rt, lsurv, emin=emin9)
    assert ok
    orc = run_genc8d7(9, emin9, 36, connected=False, dmax=10)
    print(f"  9v e>={emin9} NO-QH WITH-dense7: nodes={st['nodes']}, leaves={st['leaves']} "
          f"(deg={st['deg']}, sum={st['sum']}, d7={st['dense7']}, surv={st['surv']}), "
          f"mods={mods}, VERIFIED OK | genc8d7 -D10 oracle={len(orc)}", flush=True)
    assert len(lsurv) == 0 and len(orc) == 0

orc10_27 = run_genc8d7(10, 27, 40, connected=False, dmax=10)
orc10_26 = run_genc8d7(10, 26, 40, connected=False, dmax=10)
orc11_30 = run_genc8d7(11, 30, 45, connected=False, dmax=10)
print(f"  genc8d7 -D10 oracles: 10v e>=27: {len(orc10_27)}, 10v e>=26: {len(orc10_26)}, 11v e>=30: {len(orc11_30)}", flush=True)
assert len(orc10_27) == 0 and len(orc10_26) == 0 and len(orc11_30) == 1

# Verify the unique 11v e>=30 graph IS K6.K6 and SC-cut kills it with explicit certificate!
K6K6 = nx.Graph()
for a in range(6):
    for b in range(a + 1, 6): K6K6.add_edge(a, b)
for a in range(5, 11):
    for b in range(a + 1, 11): K6K6.add_edge(a, b)
assert nx.is_isomorphic(orc11_30[0], K6K6), "Unique 11v e>=30 D<=10 graph is not K6.K6!"
k6k6_adj = nx_to_adj(K6K6)
sc_k6k6 = g0b.generate_sc_cut_cert(11, k6k6_adj)
assert sc_k6k6 is not None and g0b.verify_sc_cut_cert(11, g0b.adj_to_nat(k6k6_adj), sc_k6k6)
print(f"  Unique 11v e>=30 D<=10 graph confirmed isomorphic to K6.K6 (degs={sorted((d for _,d in orc11_30[0].degree()), reverse=True)}); "
      f"SC-cut cert VERIFIED OK (|A|={len(sc_k6k6['A'])}, |B|={len(sc_k6k6['B'])}, paths={len(sc_k6k6['pathsA'])}+{len(sc_k6k6['pathsB'])})", flush=True)


print("\n=== 2. DEEP DELTA = 10 PIPELINE CALIBRATION (9v e>=21 -> 10v e>=24 -> 11v e>=27) ===", flush=True)
# Run full Stage 1-4 pipeline at D=10 with emin9=21, emin10=24, emin11=27!
for mode_label, hsc in [("D=10 hered SC-cut", True), ("D=10 baseline (no hered SC)", False)]:
    t1 = time.time()
    rt, lsurv9, st9, _, mods9 = g0b.generate_9v_base_tree(emin=21, use_dense7=True, order_mode="lex")
    ok, _ = g0b.verify_9v_base_tree(rt, lsurv9, emin=21)
    assert ok
    b9 = g0b.IsoCanonBank(9)
    for _, A_nat in lsurv9:
        ridx, perm = b9.register_or_match(g0b.nat_to_adj(9, A_nat))
        assert g0b.verify_iso(9, A_nat, b9.reps_nat[ridx], perm)
    v9 = []
    sc9_cnt = 0
    for ridx, adj in enumerate(b9.reps_adj):
        if hsc:
            sc = g0b.generate_sc_cut_cert(9, adj)
            if sc is not None and g0b.verify_sc_cut_cert(9, b9.reps_nat[ridx], sc):
                sc9_cnt += 1; continue
        v9.append(ridx)
    p9_adj = [b9.reps_adj[i] for i in v9]; p9_nat = [b9.reps_nat[i] for i in v9]
    c9_10, b10, cnt9_10 = g0b.generate_attach_step(9, p9_adj, 24, D=10)
    ok, _ = g0b.verify_attach_step(9, p9_nat, 24, c9_10, b10.reps_nat, D=10)
    assert ok
    v10 = []
    sc10_cnt = 0
    for ridx, adj in enumerate(b10.reps_adj):
        if hsc:
            sc = g0b.generate_sc_cut_cert(10, adj)
            if sc is not None and g0b.verify_sc_cut_cert(10, b10.reps_nat[ridx], sc):
                sc10_cnt += 1; continue
        v10.append(ridx)
    p10_adj = [b10.reps_adj[i] for i in v10]; p10_nat = [b10.reps_nat[i] for i in v10]
    c10_11, b11, cnt10_11 = g0b.generate_attach_step(10, p10_adj, 27, D=10)
    ok, _ = g0b.verify_attach_step(10, p10_nat, 27, c10_11, b11.reps_nat, D=10)
    assert ok
    # Close all reached 11v e>=27 reps by SC-cut (no QH!)
    sc11_ok = 0; open11 = []
    for ridx, adj in enumerate(b11.reps_adj):
        sc = g0b.generate_sc_cut_cert(11, adj)
        if sc is not None and g0b.verify_sc_cut_cert(11, b11.reps_nat[ridx], sc):
            sc11_ok += 1
        else:
            open11.append((ridx, g0b.adj_edge_count(adj), sorted((a.bit_count() for a in adj), reverse=True)))
    print(f"  {mode_label:28s}: 9v={len(b9.reps_nat)} (surv={len(v9)}), 9->10 att={len(c9_10)} -> 10v={len(b10.reps_nat)} (surv={len(v10)}), "
          f"10->11 att={len(c10_11)} -> 11v={len(b11.reps_nat)} (SC-cut={sc11_ok}, open={len(open11)}: {open11}) ({time.time()-t1:.2f}s)", flush=True)
    if hsc:
        b9_d10, b10_d10, b11_d10 = b9, b10, b11

# Cross-check D=10 e>=21/24/27 against genc8d7 -D10!
o9_21 = run_genc8d7(9, 21, 36, connected=False, dmax=10)
o10_24 = run_genc8d7(10, 24, 40, connected=False, dmax=10)
o11_27 = run_genc8d7(11, 27, 45, connected=False, dmax=10)
o11_27_sc = sum(1 for g in o11_27 if g0b.generate_sc_cut_cert(11, nx_to_adj(g)) is not None)
o11_27_open = [(i, g.number_of_edges(), sorted((d for _,d in g.degree()), reverse=True))
               for i, g in enumerate(o11_27) if g0b.generate_sc_cut_cert(11, nx_to_adj(g)) is None]
print(f"  genc8d7 -D10 oracles: 9v e>=21: {len(o9_21)}, 10v e>=24: {len(o10_24)}, 11v e>=27: {len(o11_27)} "
      f"(SC-cut={o11_27_sc}, non-SC-cut={len(o11_27_open)}: {o11_27_open})", flush=True)
assert len(b9_d10.reps_nat) == len(o9_21)


print("\n=== 3. CALIBRATION (1,6) AT DELTA = 10: cor13_edges (U(13) <= 36 < 40) ===", flush=True)
# Exact K4D10M.Ladder.P(m) recurrence (without HamCert, without SC-cut) vs with HamCert vs with SC-cut!
def compute_ladder(u8, allow_k6k6, max_n=15):
    U = [0] * (max_n + 1)
    for m in range(1, 7): U[m] = m * (m - 1) // 2
    U[7] = 17
    U[8] = u8
    for m in range(9, max_n + 1):
        best = U[m - 1] + 3
        for a in range(1, m):
            best = max(best, U[a] + U[m - a])
        for a in range(2, m):
            b = m + 1 - a
            if b < 2: continue
            val = U[a] + U[b]
            if not allow_k6k6 and a == 6 and b == 6:
                val -= 1  # K6.K6 forbidden by Delta<=9 or SC-cut
            best = max(best, val)
        U[m] = best
    return U

U_k4d10_plain = compute_ladder(20, True, 13)
P_k4d10_exact = [0, 0, 2, 6, 12, 20, 30, 34, 40, 46, 52, 60, 66, 72]
assert [2 * U_k4d10_plain[m] for m in range(14)] == P_k4d10_exact
U_ham_d10 = compute_ladder(19, True, 13)
U_ham_d9 = compute_ladder(19, False, 15)
print(f"  K4D10M.Ladder (no HamCert):       U(1..13) = {U_k4d10_plain[1:]} -> cor13_edges = {U_k4d10_plain[13]} < 40 (exact 2*U == Lad.P!)", flush=True)
print(f"  With HamCert (U(8)=19, D=10):     U(1..13) = {U_ham_d10[1:]} -> U(13) = {U_ham_d10[13]} < 40", flush=True)
print(f"  With HamCert + no K6.K6 (D=9):    U(1..15) = {U_ham_d9[1:]} -> U(13) = {U_ham_d9[13]}, U(15) = {U_ham_d9[15]} < 43", flush=True)

# Check exact max edge count among non-SC-cut 11v D<=10 graphs:
o11_28_open = [g for g in o11_27 if g.number_of_edges() >= 28 and g0b.generate_sc_cut_cert(11, nx_to_adj(g)) is None]
o11_29_open = [g for g in o11_27 if g.number_of_edges() >= 29 and g0b.generate_sc_cut_cert(11, nx_to_adj(g)) is None]
max_e_sc10 = max((g.number_of_edges() for g in o11_27 if g0b.generate_sc_cut_cert(11, nx_to_adj(g)) is None), default=26)
print(f"  At D=10: 11v e>=28 non-SC-cut={len(o11_28_open)}, e>=29 non-SC-cut={len(o11_29_open)} => U_sc,10(11) <= {max_e_sc10} (< 30!)", flush=True)
assert len(o11_29_open) == 0 and max_e_sc10 == 28
print(f"\nDELTA = 10 CALIBRATION COMPLETED ({time.time() - t0:.2f}s)!", flush=True)
