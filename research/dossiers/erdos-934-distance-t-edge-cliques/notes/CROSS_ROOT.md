# CROSS_ROOT — round 12 (2026-12-06): global constraints vs the model configurations

> **Status banner (round 17, 20:52 PT).** The combined C3 + C4(3a) + Lemma 4.3 bound (α ≤ O(2^{t/3}t^{8/3}ε) for uniform-p models) uses ρm ≤ O(2^t tε) and is **CONDITIONAL on (P)** for general graphs; it stands as a statement about the uniform model configurations. (P): the step Σ_K|K| = Σ_x m(x) ≤ C·2^t·tε|S| (equivalently ρm ≤ O(2^t tε)) for overlapping small pieces from different roots is NOT proved. Lemma P / Lemma 4.3 / Lemma 2.2 bound per-piece mean κ̂ (or collisions), which only controls Σ_x m(x)κ̂(x), not Σ_x κ̂(x) (agy R4 §1.1; accepted, round 16.3).


Brainstorm and tests: NEON_E934_21.md (one interactive agy session; scripts in `scripts/neon21/`). This note gives my assessment and independent checks.
Models: M1 = Escape 2′ block-sign / Johnson-block expanders (the 2^{−t/2} wall). M2-A and M2-B = even-spread small pieces meeting Lemma 6.4's √(tε) (NEON_E934_20 Item 8b). M3 = Hadamard Escape 1.

## Outcome
| Candidate (category) | M1 | M2-A | M2-B | M3 | My status |
|---|---|---|---|---|---|
| C1 Shearer / joint entropy across roots (a) | no | no | no | no | accept the no-go reasoning: I(e;V) = 0, and the windows lose only O(C_B²) = O(ε) bits |
| C2 lifted lateral operator / R_t(A_H/Δ) (b) | only hub-free transverse M1 | no | no | no | its ‖R_t‖_F part is broken on hubs (Neon) |
| **C3 global spectral piece energy ‖M_{t−1}Z‖_F² (b)** | no | **KILLS** (Ω(t³4^{−t}) ≪ ε ≪ t^{−5}) | no | no | load-bearing steps checked independently (below). Needs bounded NB multiplicity D_{u,v} = O(1) on the pieces, which M2-A has (girth 2t−2) |
| **C4 global cut-conductance of U_small + out-edge root excess (c)** | no | no | **KILLS** (ε ≪ t^{−5}) | no | proof re-derived. One gap fixed: d(v,u) can be t+1 (see below) |
| C5 p-th moment Lemma 6.4 (c) | no | no | no | no | improves only below 2^{−t} |
| C6 Y_unbal / L¹ β̂ / odd cycles / KST (d) | stated k = 1/(tε) only (factor t) | no | no | exact uniform M3 only | the repaired versions survive (M1 with k = c/ε; M3 via TD / PG(3,q)) |
| C7 distance-2 flag averaging (d) | no | no | no | no | pair averaging squares M/|S| into O(ε) |

**How C3 kills M2-A (the mechanism, as I read it).**
- Pieces shared by M ≈ 2c√(ε/t)Δ^{t−1} roots each are few: N = (3t/c₀)2^{t−1}.
- Each piece's sign vector z_K forces ‖M_{t−1}z_K‖² ≳ |R(K)|·|K|/4. Summed, the lower bound is (3/2)αΔ^{2t−2}.
- M_{t−1} is close to the NB polynomial q_{t−1}(A_H): E = (A_H + Δ/2)M_{t−1} − (Δ/2)J has ‖E‖_F² = O(tε)Δ^{2t}.
- So M_{t−1}Z lives on the band where A_H ≈ −Δ/2. There each column has energy at most ((½+δ)Δ)^{2t−2}, and there are only N columns.
- Upper bound: O(m t³ε) + O(t2^{−t}) + 2m‖D‖_F². With m = t and girth-(2t−2) pieces, this is below (3/2)c√(tε).
- In general C3 forces m ≥ Ω(α/(t³ε)) whenever D = O(1).

**How C4 kills M2-B.**
- In M2-B, ρ = α forces |R(x)| = |B(x)| = 2Δ^{t−1} for every x ∈ U_small.
- Geodesic isoperimetry gives e_H(U, S∖U) ≥ ρ(1−3ρ)Δ|S|/(t−1).
- Each boundary edge xu with v ∈ R(x) has u ∉ V₁(v): since L₁(v) is induced, otherwise u would lie in x's piece, inside U. So either d(v,u) = t−1 or u is "bad" for v. Hence (|R(x)| − Δ^{t−1})⁺ is charged to the bad sets, and Σ_v|bad(v)| = O(t²ε)Δ^{t−1}|S|.
- Result: c√(ε/t) ≤ O(t²ε), a contradiction for ε ≪ t^{−5}.

**Gap found and fixed (C4(2)).** Neon wrote d(v,u) ∈ {t−1, t}. In a t-clique, two vertices of S can be at distance t+1: my check found far pairs on greedy cliques. Replace "bad(v)" by ((A_t(v)∖B(v)) ∪ Z₀(v) ∪ (S ∩ N_{≥t+1}(v))). The extra set is O(1/Δ + ζ + ρ)Δ^{t−1} per root (T_GEN: non-class N_{≥t+1}), which is O(ε) on average, so the conclusion is unchanged.

**Combined M2 ceiling (Neon; arithmetic re-checked by me).**
- Combining C3 + C4(3a) + Lemma 4.3 for models with uniform p = α/ρ, ρ ≤ ¼ and D = O(1): α ≤ O(2^{t/3}t^{8/3}ε).
- That sits exactly at the Hölder threshold, so fed into C′ it gives only ε ≪ 2^{−t}/poly(t). It does **not** remove H_mass.
- Remaining M2 window: (i) small pieces with D_{u,v} ~ Δ (generalised (t−1)-gon pieces); (ii) non-uniform p; (iii) exponent 1/3 → < 1/3.
- For ρ > ¼ with δ ≡ 0: α ≤ O(2^t tε²), which gives ε ≪ 2^{−5t/6}.

## No-go for M1 (repaired, k = c/ε) and M3 (TD- or PG-repaired)
None of the seven candidates kills them. The reason, which I agree with:
- They have α = 0 (only large pieces).
- Every linear O(ε) rooted budget is saturated but not exceeded: κ, ω, β, ‖C_B‖²/j² are all Θ(1/k).
- The global defect ‖E‖_F² is O(ε)Δ^{2t}.
- Every piece-energy, entropy or conductance functional sees them only through the root multiplicity m_max ≥ r ≳ 1/ε, and that multiplicity makes the spectral bounds vacuous: m·t²ε ≥ t².
- What all of these candidates miss is the L^∞ twin spike C_{u₁,u₂} = +1 on twin blocks of size Δ/k, together with the global routing N₂(u₂) ⊆ Y_unbal(u₁), N_{t−1}(u₂) = N_{t−1}(u₁). Killing M1 or M3 needs either a non-realisability proof for that routing in an actual graph, or a constraint sensitive to L^∞ correlations rather than L²/L¹ averages.

## PG(3,7) Escape-1 costs (`scripts/lat2t/e1_pg_costs.py`, exact BFS, 0 violations, q = 2, 3, 5, 7)
- Level 2 has no collisions.
- NB 3-walks through the twins number qΔ(Δ−1) and hit q²Δ pool lines, each exactly q+1 times. So κ_tw = q³/Δ² = (1/r)·q³/|C|. At q = 7: κ_tw = 0.1056 vs the array's 1/r = 0.1231 (ratio 0.857 = 1 − O(1/q)), so κ_tw/ε_array = 1.715 (array: 2).
- X₃-type Σ_pool p(p−1)/Δ⁴ = 0.01512 vs the array's 1/r² = 0.01516.
- Twin distance-profile correlation over the pool: C = 1 − 4(Δ−1)/|pool| = 0.921 at q = 7, i.e. 1 − O(1/Δ). The array requires exactly +1.
- **So the PG realisation reproduces the array's rooted costs to leading order, with relative errors O(1/q) = O(Δ^{−1/2}).** It neither kills nor strengthens M3 at the rooted level. Neon's TD(Δ/r, Δ−1) variant reaches O(1/Δ) (NEON_E934_21, C6).

## My independent checks (`scripts/lat2t/cross_root_check.py`, logs in `logs12/`)
Exact checks on true cliques plus greedy cliques (t = 3, 4), with piece families taken as random sets of L₁(v) components:
- C4(2): u ∉ V₁(v) and d(v,u) ≥ t−1, pointwise and summed, with the corrected bad set;
- C3(2): ‖Z‖_op² ≤ m_max;
- C3(3) raw lower bound;
- C3(4): the exact spectral split with the true low-band max of |q_{t−1}(λ)|.

There were 1,812 checks and 0 violations. Coverage is thin: few pieces, few boundary edges, and the d = t+1 case never occurs at a boundary edge. These are all model-level kills: M2-A and M2-B are rooted-constraint arrays, not graphs.
