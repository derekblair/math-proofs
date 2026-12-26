# Δ = 6, t = 4: regular graphs of girth ≥ 7 (self-contained summary, round 19)

**Theorem.** Let H be a 6-regular graph of girth ≥ 7 whose edges are pairwise at distance ≤ 4 in L(H), i.e. any two edges have endpoints at distance ≤ 3. Then |E(H)| ≤ 1296 = 6⁴.

Status: **PROVED, computer-assisted.** All finite checks use exact rational arithmetic, and every square root is bounded rigorously. Scripts are in scripts/lat2t/r18 and r19. Independent pieces: my code, plus agy's R8 framework, which I re-derived step by step (LOG 17.8–19.0).

Together with |E| ≤ 1306 for all graphs of maximum degree 6 (Thm R8.3), the open cases at (t, Δ) = (4, 6) are now:
- 6-regular graphs of girth ≤ 6;
- non-regular G, or H ⊊ G,
both with 1297 ≤ |E| ≤ 1306.

## 1. Deficit identity at a root
- **Setup.** Fix v and put δ = 1311 − |E|. Since H = G is 6-regular of girth 7, the ball B₃(v) is a tree with N₁, N₂, N₃ of sizes 6, 30 and 150. Lateral edges (inside N₃) join different branches; call their number e(v).
- **Far vertices.** For x ∈ N₄(v), let S(x) = {i : d(u_i, x) = 3}. Then |S(x)| = m(x), the number of neighbours of x in N₃.
- **F2.** An edge xy with both ends outside B₃ satisfies S(x) ∪ S(y) = [6]. Hence N_{≥5} = ∅.
- **Identity.** With y = (0, 1/10, 1/4, 1/2, 3/4, 9/10, 1), δ = 2e + Σ_{x∈N₄} s(k(x)) + Σ_{xy ⊆ N₄} (y_{k(x)} + y_{k(y)} − 1), where s(k) = k/2 − y_k(6 − k) = 0, 0, 0, ½, 8/5, 3. Every term is ≥ 0. (Instance of Lemma R8.2a; the general identity is tested in r17/id_check.py.)
- **Class equations.** Let V_r = {x : k(x) = r}. Then Σn_r = 250 − κ and Σ r·n_r = 750 − 2e, where n = 437 − κ and δ = 3κ. The edge-class equations follow from q(x) = 6 − r.
- **Finiteness.** These bounds make the set of profiles (n_r, e_ab, e) finite. For κ = 0..4 it has 1 + 19 + 154 + 788 + 3038 profiles; κ ≤ 1 is also covered by R8.3.

## 2. Three Frobenius quantities at a root
- **Setup.** Let f_x = 1_{S(x)} ∈ {0, 1}⁶, and let P₀ be the orthogonal projection, on symmetric zero-diagonal 6×6 matrices, killing the row-sum directions.
- **E_good.** Let B* = V₃, and let E_good be P₀ applied to the off-diagonal part of Σ_{x∈B*} f_x f_xᵀ.
  - H[V₃] splits into 10 bipartite graphs K_r, one per pair {S, Sᶜ}. Each has no C₄ or C₆ and has degrees 3 + (3 − m) − t.
  - Counting length-3 paths gives s_r² ≥ 30s_r − 26T_r, a Moore-type bound.
  - Hence ‖E_good‖² = 2Σs_r² − N²/5 ≥ LB := 8(15N/2 − N²/40 − 13T/2), where N = n₃ and T = e₃₄ + e₃₅.
- **E_bad.** E_bad = Σ_Q c_Q E_Q, where c_Q counts the V₂ and V₄ vertices of pair Q. So ‖E_bad‖² = cᵀGc, with G = 6/5, −3/10, 1/5.
  - It is bounded by (6/5)S², or exactly by integer maximisation under three constraints:
    - Mantel: b_Q ≥ max(⌈e_Q/2⌉, e_Q − ⌊a_Q²/4⌋);
    - balance: spread_i(B_i − A_i + m_{5,i} − n_{1,i} − λ_i) ≤ ⌊T/3⌋, where λ_i is the number of lateral endpoints in branch i;
    - the totals.
- **E_all.** E_all = E_good + E_bad, and its entries are a_v(i, j) − 50 = M_ij + ε_ij.
  - M_ij = Σ_{z ∈ br_j ∩ N₄(u_i)} (k^{(u_i)}(z) − 3) is computed in the frame of u_i. Its row sums split as P(u_i, v) − Q(u_i, v).
  - ε is local to v, with |ε_ij| ≤ 2h_ij + π_ij. So N(ε) ≤ 2√2·e + e(e − 1).

## 3. Double counting
- **Per root.** ‖P₀ sym M(v)‖ ≥ ‖E_good‖ − ‖E_bad‖ − N(ε) ≥ √LB − √F_bad − N_ε.
- **Summed over roots.** Σ_v ‖P₀ sym M(v)‖² ≤ Σ_u Σ_{v∈N(u)} (P(u, v)² + Q(u, v)²) ≤ Σ_u U(u). Here U is bounded by max·sum, or by Popoviciu with spread ⌊T/3⌋ + e + n₁ + n₅.
- **Conclusion.** If every profile has U < (√LB − √F_bad − N_ε)₊², summing over the vertices gives a contradiction. The exhaustive check confirms this for every profile with κ ≤ 4, i.e. |E| ≥ 1299. Since 3 | |E|, this leaves |E| ≤ 1296. ∎

## 4. Lean plan (queued behind the disk gate)
1. **Lean statements:**
   - the deficit identity (ID) for 6-regular girth-7 roots, as a Finset sum identity;
   - the Moore-type class bound;
   - the P₀ Gram facts, as decide/norm_num on 15×15 rational matrices;
   - the row identity with the ε bounds;
   - the double-counting lemma.
2. **Finite part:** export the profile list together with per-profile rational certificates (U bound, F_bad bound, √ brackets). Check them in Lean by `decide` / `norm_num`, or use a verified-checker pattern: a small Lean program that checks a certificate file.
3. **Expected cost:** high for (1), because graph-theoretic bookkeeping in Mathlib is slow to write. (2) is mechanical.
