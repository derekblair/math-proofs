# BRIEF E934-28: Δ = 6, t = 4: regular girth ≤ 6, then stability (round 19)

Setting: G has Δ(G) ≤ 6 and H ⊆ G is a 4-clique in L(G)⁴. Target: |E(H)| ≤ 1296.

Proved so far (snapshot /var/tmp/e934neon28/snap):
- |E| ≤ 1306 in general (your R8.3).
- **6-regular H = G with girth ≥ 7 ⇒ |E| ≤ 1296** (REG8_18.md, §Round 19; scripts reg7_mink*.py, reg7_exact.py, reg8_exact.py, reg7_try.py).
  - The key new tool is a per-vertex Minkowski split. At root v, D = M + ε, where M is the u_i-frame main term (row sums P, Q at u_i) and ε is a correction that is local to v.
  - This gives ‖P₀ sym M‖ ≥ ‖E_good‖ − ‖E_bad‖ − N(ε) and Σ_v ‖P₀ sym M‖² ≤ Σ_u U(u).
  - So each profile only has to satisfy U < (√LB − √F_bad − N_ε)₊².
- id_check.py is a tested implementation of the deficit identity (ID).

Work dir: /var/tmp/e934neon28/work.

Rules:
- Read-only except the work dir.
- At most 1 process at a time, each under `ulimit -v 4000000` and `timeout 900`.
- No installs, no network, no git, no external contact; do not touch tmux sessions.
- Label every claim PROVED / SKETCH / GAP. Finite checks must be exhaustive over a set that is proved finite, with a completeness argument. Be adversarial.

## Task R10: 6-regular H = G of girth 6 (δ ∈ {6, 9, 12}, i.e. |E| ∈ {1305, 1302, 1299})
The new features compared with girth 7 are:
- p₃(z) ∈ {2, 3} vertices in N₃(v), costing 4.5 / 11.25 at γ = 5/8 and 3 / 9 at γ = 1. Identity (ID) holds at every γ simultaneously.
- f_x vectors that are not 0-1 (w > k).
- R₄(v) possibly nonempty (a k = 6 vertex can have q ≥ 1).
- C₆'s inside the classes K_r. Lemma R8.3b then carries a −3·#C₆(H[B*]) term, which has to be charged globally, e.g. via #{v : C ⊆ B*(v)} and c₆(w).
  - Hint: g(LB − t) ≥ g(LB) − t, so global charges can be pushed onto per-vertex tests.
- Corrections to the u_i-frame row identity a_v(i, j) − 50 = Σ(k^{(u_i)} − 3) + ε_ij coming from C₆'s through v and through u_i.

Derive the profile equations and all corrections with proofs, extend the per-vertex Minkowski test, and run it exhaustively. If it fails, report exactly which profiles survive and why.

## Task R11 (if time): non-regular, or H ⊊ G, for 1297–1306
Apply the per-vertex Minkowski split to the R8.3 framework (S_clean, c₂, c₃,miss, b_j). Report the largest δ you can close.

Write work/R10.md, then work/R11.md, with scripts work/verify_r10.py and work/verify_r11.py. Print R10-DONE / R11-DONE.
