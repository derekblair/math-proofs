# PLAN_K4D10 — k = 4, Δ = 10, target |C| ≤ 49 = 7(Δ−3)  (native, Neon review pending)
Revision 2 (2026-12-01 ~14:00 PST; rev 1 ~13:15). Author: native coordinator. Every statement is *native, Neon review pending*.
Sharpness: hairy K7 (K7 + 4 pendant C-edges per vertex) gives 49. G_k^{(t)} family gives 6Δ−14 = 46.

## 0. Framework (unchanged from K4D11 §0)
Tutte–Berge barrier U of H = C-graph, T = Σ⌊|Q_i|/2⌋, |U| + T ≤ 7; |C| ≤ C_in + Σ n_x + e(H−U),
n_x ≤ Δ − deg_U(x); sharp lemma; weight-8 cycle lemma; staircase route (valid Δ ≥ 7).
Naive cell bound B(|U|,T) = Δ|U| − e(G[U]) + e(H−U); violation ⇔ |C| ≥ 50.

## 1. What breaks at Δ = 10 (checks/cellmap.py, checks/wall2_arith.py, checks/w70d.py)
| cell | naive (true ex) | status at Δ=11 | status at Δ=10 |
|---|---|---|---|
| strict deficit |U|≤4,T≤2 | ≤ 54 at Δ=11 | ok | (4,2) = 50 BREAKS by 1 → §3.1 hand |
| (5,0) | 50 | ok (55 ≤ 56) | BREAKS by 1 → §3.1 hand + typecp2 |
| (3,3) | 51 | ok | BREAKS → Lemma K7C (§2) |
| (2,5) | 51 (Lean ex 34 → 54) | ok | BREAKS → §4 (K7·K5 via K7C; K6·K6 open) |
| (1,6) | 52 | ok | BREAKS → §4 (K7+K7 via K7C; 13-vertex single comp open) |
| (0,7) | 45 true / 56 Lean (CPW) | ok | needs ex(15,C8)≤49, ex(13)≤46 in Lean → §4 |
| (3,4) | 54 | Lemma B + cell_gen (≤56) | BREAKS: cell_gen gives 55; [2,2] hand; [3,1] K7C if ≥18; K7−4 and 9-vertex hub type open |
| (4,3) | 61 | §6/§7 | re-do: dense ≥18 → K7C; sparse 10–17 new finite cases |
| (5,1),(5,2) | 53, 60 | W5, Lemma Q | (5,1): typecp2; (5,2): Lemma Q re-check at Δ=10 + typecp2 with Q variants |
| (6,0),(6,1) | 60, 63 | Wall 2 passes | Wall 2 FAILS (d=1 case1/2b) → typecp2 over all F |
| (7,0) | 70 | W70 (bad=0) | W70 abstraction bad = 13 (5 F-classes) → typecp INFEASIBLE all 13 |

## 2. Lemma K7C (new, native; replaces cell_gen/Lemma-B closures)
If K ⊆ V(G), |K| = 7, G[K] = K7 − M with |M| ≤ 3 and τ(C[K]) ≥ 3 (e.g. e_C(K) ≥ 12), then |C| ≤ 7(Δ−3).
Proof: (i) v ∉ K has ≤ 1 neighbour in K (HC7-3 Hamilton path + v). (ii) a C-edge disjoint from K would need
N_K(a) ∪ N_K(b) (≤ 2 vertices) to cover C[K]: impossible; all C-edges meet K. (iii) |C| ≤ e_C(K) + Σ_K(Δ − deg_K)
≤ 7Δ − e_G(K) = 7(Δ−3) + |M|. (iv) for uv ∈ M, not both u and v have C-edges leaving K (a = b or a~y contradict (i),
a~b closes u a b v + 6-vertex v–u path of K7−M); the vertex cover Z of M so obtained loses ≥ Σ_Z (Δ−6+d_M) ≥ Δ−6+|M|.
Path facts: checks/k7c_paths.py (all M, |M| ≤ 3: Hamilton-connected and P6 between non-adjacent pairs) bad = 0.

## 3. Cells closed (or closed computationally)
3.1 (4,2), (5,0): violation forces e(G[U]) = 0, s ≡ 0, n ≡ 10; F ⊇ C4 with realizers ≥ 8 → C8. (hand)
3.2 (3,3): violation ⇒ 7-vertex component with ≥ 20 C-edges ⇒ K7C. (hand)
3.3 (7,0): checks/w70d.py (abstraction) bad = 13; search/typecp.py (type-count CP-SAT, sound relaxation)
     INFEASIBLE on B1, B2 (all n) and on each of the 11 bad minimal vectors of B3–B5 (search/runbad*.out).
3.4 (5,0), (6,0), (5,1), (6,1): search/typecp2.py over all F classes and Q ∈ {K2, P3, K3} (runcells.sh; results
     search/cells_*.jsonl).
3.5 (1,6)[3,3], (2,5)[3,2], (3,4)[3,1] with ≥ 18 C-edges in the 7-comp: K7C. (3,4)[2,2]: two K5 comps + cross
     strong-clique edges give two independent cross edges and a C8 (5 + 3 vertices). (hand)

## 4. Open finite cases (new at Δ = 10)
O1 (3,4)[4]: 9-vertex component, ≥ 20 C-edges, no 7-set with ≥ 18 edges (dense7: exists, K3 ∨ (I6 + e) hub type).
O2 (3,4)[3,1]: 7-comp = K7 − 4 exactly (17 C-edges) + triangle, e(G[U]) = 0, n ≡ 10.
O3 (2,5)[5]: 11-vertex component ≥ 30 C-edges without dense 7-set (dense7: K6·K6 exists).
O4 (1,6)[6]: 13-vertex ≥ 40; (0,7): 15-vertex ≥ 50 (dense7 runs pending); Lean needs ex-type bounds beyond Ex11_34.
O5 (4,3): sparse sub-cases 10 ≤ e(H−U) ≤ 17 (Δ=11 had 13–15).
O6 (5,2): Lemma Q is Δ-free; the closure arithmetic of K4D11 §9 must be redone at Δ = 10 (σ_x := 6 + d_F − n_x).

## 5. Order (binding)
1. Close O1–O6 on paper with computer cross-checks. 2. Turn typecp certificates into explicit-witness trees (Lean
   cannot import CP-SAT proofs; see CRITIQUE E3). 3. Only then Lean, one module at a time, ≤ 100 leaves, ≤ 1000 MiB.

## 6. Rev 2 status (2026-12-01 ~14:00 PST) — supersedes §3–§4 where they differ
- (7,0): closed computationally (w70d bad 13 → typecp INFEASIBLE ×13).
- (6,0): SDR abstraction bad = 0 (checks/w6d.py). (6,1): bad = 2 vectors, one F-class (K4 + 2 isolated) → Lemma K4P (hand).
- (5,0),(5,1),(5,2): Lemma-Q setting q52_reduce_d10 bad = 0; e_out ≤ 7: w5_d10 bad 8 in 3 F-classes → star class by
  Lemma K4P, other two by typecp2 × 11 Q-variants (cells_w5.jsonl, 22/22 INFEASIBLE).
- (4,2),(5,0),(3,3): hand. (3,4)[2,2]: hand. Lemma K7C closes every case with a 7-set spanning ≥ 18 C-edges.
- Exhaustive C8-free component lists (geng + exact hereditary PRUNE, connected, Δ ≤ 10, no 7-set with ≥ 18 edges):
  8v≥20: 0 · 9v≥20: 71 · 10v≥30: 0 · 11v≥30: 1 (K6·K6) · 12v≥40: 0 · 13v≥40: 0 · plain 14v≥50: 0 · 15v≥50: (running).
  ⇒ (1,6) closed; (2,5) closed (K6·K6 by hand, PROOF note in LOG 14:00); (0,7) pending 15v; (3,4) residue = 71 Q9 +
  10 (K7−4)+K3 → search/cells34.py (typecp2, maxconn 1→2).
- (4,3): e_out ≤ 11 abstraction bad = 0 (checks/wud.py); 12 ≤ e_out ≤ 17 → search/cells43.py (368 Q × bad F, ~1470 runs);
  e_out ≥ 18 → K7C.
- **Lemma K4P (hand).** If G[U] ⊇ K4 on {x,y,z,w}, v ∈ U is G-adjacent to none of them, and each R_x := N_ext(x) ∩
  N_ext(v) has ≥ 5 elements (sharp lemma with n_x ≥ 7, n_v ≥ 7) while |N_ext(v)| ≤ 10, then some c ∈ R_x ∩ R_y and
  v a z w y c x b v is a C8 (a ∈ R_z∖{c}, b ∈ R_x∖{a,c}).
