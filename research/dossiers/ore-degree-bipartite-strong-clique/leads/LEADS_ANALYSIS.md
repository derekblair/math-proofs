# Leads after NEW-1 (pair overlap in B_Y; second root in F) — analysis at the NEW-1 extremum
NEW-1 recursion extremum (sc/ext_new1.py), σ = 1: t = Δ ≈ 0.4325, d = Δ(F) ≈ 0.3595, E = |E(F)| ≈ 0.0817
(= its cap: F itself extremal with u_F = d/(1−t) ≈ 0.634, σ_F = σ − Δ), h = Σh_x = t² (cap h ≤ Δ² binds, b1 < w₊),
Π ≈ 0.0268, p = E/(h+E) ≈ 0.272, q ≈ 0.728.
Forced exact-tightness profile: h_x = qt, f_x = pt, h_x + f_x = t for active x ∈ B_X (|B_X| ≈ t/q ≈ 0.594);
f_y = d, g_y = |N(y)∩A| = pt ≈ 0.118 for y ∈ B_Y (|B_Y| ≈ E/d ≈ 0.227); π_x = 0 (Π = Π_Y); every a ∈ A has
H-degree t (K := H[A,B_X] is (t)-regular on A, density q); deg_G v ≈ σ − Δ − Π/Δ ≈ 0.506, so |C| ≈ 0.073 with
every c ∈ C of H-degree Δ (|E_H(C)| = Δ|C| tight).

## Lead 1: pair overlap in B_Y
- Valid fact: for y ∈ B_Y, every x ∈ N_F(y) is G-adjacent to all of M_y := A ∖ N_G(y) (|M_y| ≥ t − g_y).
  At tightness h_x = qt = |M_y| ⇒ N_K(x) = M_y for all x ∈ N_F(y): K is a union of bicliques (X_j, M_j) over
  F-components. Pairs y1,y2 with g_{y1}+g_{y2} < t share a common non-neighbour a, so N_F(y1) ∪ N_F(y2) ⊆ N_G(a).
- Summed version Σ_a |N_F(Y_a)| ≤ Σ_a |N_G(a) ∩ B_X| (Y_a = B_Y ∖ N(a)) gives tE − Σ_y f_y g_y ≤ d(h + π_X),
  which is WEAKER than Step 1 (since f_x ≤ d). No gain.
- K–K closeness: two K-edges ax, a'x' (a≠a', x≠x') need ax' or a'x ∈ G, or a same-side G-edge aa' / xx'.
  With M_j random-like of density q, the fraction of pairs needing a same-side edge is (1−q)² ≈ 0.074; the
  same-side degree slack (a: ≈ 0.073σ, x: ≈ 0.09σ) can cover ≈ 16% of pairs. NOT binding at the extremum.
- K–F closeness is automatic (a ∉ N(x') ⇒ a ∈ N(y) for every F-edge x'y). → DEAD END (no binding constraint).
## Lead 2: second root in F / other roots
- Every active x ∈ B_X also has H-degree Δ, so x is a legal KMP root. Re-rooting at x: its A_x = M ∪ N_F(x), and
  v ∈ B'_X with edges va (a ∉ M) in F'; profile appears self-consistent (no contradiction found by hand).
- Root v_F of F: F sits at its own extremum (u_F ≈ 0.634 > 1/2); the recursion already applies KMP inside F.
  → no binding constraint found.
## C-side (found while checking): |E_H(C)| = Δ|C| needs each c ∈ C to have Δ H-edges, but A and B_X are
  H-saturated at tightness, so these go to B_Y (room Δ − f_y ≈ 0.073 each, or F-isolated B_Y vertices) or C.
  F-isolated y with an H-edge cy must reach all K∪F edges. [ORIGINAL TEXT, WRONG: "deg c + deg y ≥ 1 + Δ + τ(K∪F)
  ≈ 0.87 ≤ 1 — feasible. NOT binding."] CORRECTED: the cover of K∪F needs ≥ (h+E)/Δ ≈ 0.62σ vertices (not ≈ t), and
  together with v, c and N_H(c) this exceeds the budget σ at the extremum: the C-side constraint IS binding (see
  Correction below).
## Conclusion
At the NEW-1 extremum the K–K and K–F closeness constraints have slack, so both leads (pair overlap in B_Y;
second root in F) are dead ends as local inequalities. The C–K / C–F (C-side) constraint does bind (corrected
below), but numerically it is worth only ≈ 0.001. Pushing toward 1/4 seems to need a global/averaging method
(e.g. local flag algebras normalised by Ore-degree, cf. Davey et al. 2607.17421 and Lu et al. 2611.38638).

## Correction (after the independent AI review LEADS5)
The earlier claim that the C-side has no binding constraint was wrong: I used cover size τ ≥ t, but the cover U of K∪F must have size ≥ (h+E)/Δ ≈ 0.62σ. The C-side constraint does bind. Numerical exploration (theory/cside/, heuristic, not rigorous) shows it only gains ≈0.001 (β ≈ 0.296 estimated; binding case is C_Y–B_X edges). Lead 1 (pair overlap) and Lead 2 (second root in F) remain dead ends by themselves.

Status of the C-side lead: UNCERTIFIED, heuristic numerics only (theory/cside/model.py, scan.py, glob.py: numpy random search
+ hill climbing, which can underestimate the sup; O(1/σ) terms dropped). Estimated β ≈ 0.296. Not pursued: a rigorous
version would need ≈ 9-variable certificates for a third-decimal gain.
