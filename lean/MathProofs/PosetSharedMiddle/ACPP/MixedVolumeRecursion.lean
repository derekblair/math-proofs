import MathProofs.PosetSharedMiddle.ACPP.MixedVolume
import MathProofs.PosetSharedMiddle.ACPP.Faces

/-!
# Mixed volumes through facets: the recursion of [CP22, Lemma 6.8] and positivity

[CP22] proves the Alexandrov–Fenchel inequality for simple strongly isomorphic polytopes from
the mixed volume matrix of [CP22, §6.3], whose entries are mixed volumes of the facets of the
polytopes, and relates it to the mixed volumes of the polytopes themselves by [CP22, Lemma 6.8].
This file proves that lemma for two polytopes, and [CP22, Lemma 6.3], the positivity of mixed
volumes, from it. Both are stated for two polytopes: `V(K[m − i], L[i])` in place of
`V(P₁, …, P_m)`.

* `minkowski_succ_decomposition` (`MixedVolume.lean`) resolves the volume of `aK + bL` into the
  volumes of the pyramids over its faces, one direction `u` for each pair of faces
  `(F(K, v), F(L, v))`.
* `mixedVolume_eq_sum_binomLift` ([CP22, Lemma 6.8]): for polytopes `K, L ⊂ ℝᵐ⁺¹` with `0` in
  their interiors there is a finite set `U` of nonzero directions, one for each pair of faces,
  such that for every `i`
  `V_i(K, L) = ∑_{u ∈ U} κ_u ((m + 1 − i) h_K(u) W_u(i) + i h_L(u) W_u(i − 1)) / (m + 1)`, where
  `h_K(u)` is the support of `K` in `u`, `W_u` is the sequence of mixed volumes of the projected
  faces `π_{j u} F(K, u)`, `π_{j u} F(L, u)` in `ℝᵐ`, and `κ_u = pyramidConst u (j u)`.
* `mixedVolume_pos_of_stronglyIsomorphic` ([CP22, Lemma 6.3]): the mixed volumes of two
  strongly isomorphic polytopes with nonempty interior are strictly positive, by induction on the
  dimension: in the sum, the term of a facet `F(K, u)` is positive, because `h_K(u), h_L(u) > 0`,
  `κ_u > 0`, and the projected facets are strongly isomorphic `(m)`-dimensional polytopes in
  `ℝᵐ` ([CP22, Lemma 6.5]), to which the induction hypothesis applies.

These are the first places where the induction of [CP22, §6.4–6.5] sees the facets: the mixed
volume matrices themselves are not formalized, and nothing here is yet applied to the
Alexandrov–Fenchel inequality.

## Sources

[CP22] S. H. Chan, I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1, §6.2:
"**Lemma 6.3** (cf. [Sch14, Thm 5.1.8]). Let `P₁, …, P_m ⊂ W` be convex `m`-dimensional polytopes.
Then `V(P₁, …, P_m) > 0`." "**Lemma 6.8** (cf. [Sch14, Lemma 5.1.1]). Let `m ≥ 1`, let `A` be an
a-type of `W`, and let `P₁, …, P_m ∈ A`. Then (6.7) `V(P₁, …, P_m) = (1/m) ∑_{i=1}^d h_{P₁}⟨i⟩
V(F₂⟨i⟩, …, F_m⟨i⟩)`." With `P₁ = K[n − i] + L[i]`... the two-body form: `(6.7)` for
`P₁ = ⋯ = K[n−i], ⋯ = L[i]` and multilinearity in each argument gives the formula above, with
`W_u(j) = V(π F(K, u)[m − j], π F(L, u)[j])` the mixed volumes of the facets "translated into the
`(m − 1)`-dimensional subspace `W⟨i⟩`": here projected to `ℝᵐ` by deleting the coordinate
`j u`, which rescales the `(m)`-dimensional volume by `|det T|`, absorbed by `κ_u = 1/((m + 1)
|det T|)` with `T x = (⟨u, x⟩, π x)` the map of `volume_pyramid` (`Pyramid.lean`). [CP22] proves
Lemma 6.3 from the monotonicity of mixed volumes, which is not formalized; the proof here is an
induction on the dimension through Lemma 6.8, and uses that the polytopes are strongly isomorphic,
which [CP22] does not assume: it needs that the facets `π F(K, u)`, `π F(L, u)` of a common facet
direction `u` have nonempty interiors. The induction of [CP22, §6.4–6.5] only uses Lemma 6.3 for
strongly isomorphic polytopes.

[Sch14] R. Schneider, *Convex bodies: the Brunn–Minkowski theory*, 2nd ed., Cambridge University
Press, 2014 (cited by [CP22]; not consulted).
-/

namespace PosetSharedMiddle

open MeasureTheory Set
open scoped Pointwise

/-! ### The two lemmas of [CP22, §6.2] -/

/-- A polytope with `0` in its interior contains a negative multiple of itself: `-cK ⊆ K` for
some `c > 0`. -/
theorem exists_neg_smul_subset_of_mem_interior {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsPolytope K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, -(c • x) ∈ K := by
  obtain ⟨hne, hcpt, -⟩ := hK.isConvexBody
  obtain ⟨ε, hε, hball⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hcpt.isBounded
  have hdist : ∀ x ∈ K, dist x x₀ ≤ C := fun x hx => hC hx hx₀
  have hD : 0 ≤ C + ‖x₀‖ := by
    have := hdist x₀ hx₀
    rw [dist_self] at this
    exact add_nonneg this (norm_nonneg _)
  have hD1 : 0 < C + ‖x₀‖ + 1 := by linarith
  have hnorm : ∀ x ∈ K, ‖x‖ ≤ C + ‖x₀‖ := fun x hx => by
    have h1 : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by simp
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
    have h2 : ‖x - x₀‖ = dist x x₀ := (dist_eq_norm ..).symm
    linarith [hdist x hx]
  refine ⟨ε / (C + ‖x₀‖ + 1), div_pos hε hD1, fun x hx => ?_⟩
  have hlt : ‖(ε / (C + ‖x₀‖ + 1)) • (-x)‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε hD1), norm_neg]
    have hle : (ε / (C + ‖x₀‖ + 1)) * ‖x‖ ≤ (ε / (C + ‖x₀‖ + 1)) * (C + ‖x₀‖) :=
      mul_le_mul_of_nonneg_left (hnorm x hx) (div_pos hε hD1).le
    have heq : (ε / (C + ‖x₀‖ + 1)) * (C + ‖x₀‖) = ε * (C + ‖x₀‖) / (C + ‖x₀‖ + 1) :=
      div_mul_eq_mul_div ..
    have hdiv : ε * (C + ‖x₀‖) / (C + ‖x₀‖ + 1) < ε := by
      rw [div_lt_iff₀ hD1]
      linarith
    linarith
  have hmem : (ε / (C + ‖x₀‖ + 1)) • (-x) ∈ Metric.ball (0 : Fin n → ℝ) ε :=
    Metric.mem_ball.mpr (by simpa [dist_zero] using hlt)
  rw [← smul_neg]
  exact hball hmem

/-- The mixed volume vanishes above the dimension. -/
theorem mixedVolume_eq_zero_of_lt {n : ℕ} {K L : Set (Fin n → ℝ)} {i : ℕ} (hi : n < i) :
    mixedVolume K L i = 0 := by
  unfold mixedVolume
  split_ifs with h
  · exact absurd h.2.2 (not_le.mpr hi)
  · rfl

/-- **[CP22, Lemma 6.8], for two polytopes.** Let `K, L ⊂ ℝᵐ⁺¹` be polytopes with `0` in their
interiors. For each direction `u ≠ 0` let `j u` be a coordinate with `u (j u) ≠ 0`, so that the
projection `π_{j u}` maps the face `F(K, u)` to a polytope of `ℝᵐ`. There is a finite set `U` of
nonzero directions, with one direction for each pair of faces `(F(K, v), F(L, v))`, `v ≠ 0`, such
that for every `i`,
`V_i(K, L) = ∑_{u ∈ U} κ_u ((m + 1 − i) h_K(u) V_i(πF(K, u), πF(L, u)) + i h_L(u)
V_{i−1}(πF(K, u), πF(L, u))) / (m + 1)`. -/
theorem mixedVolume_eq_sum_binomLift {m : ℕ} (j : (Fin (m + 1) → ℝ) → Fin (m + 1))
    (hj : ∀ u : Fin (m + 1) → ℝ, u ≠ 0 → u (j u) ≠ 0)
    {K L : Set (Fin (m + 1) → ℝ)} (hK : IsPolytope K) (hL : IsPolytope L)
    (hK0 : (0 : Fin (m + 1) → ℝ) ∈ interior K) (hL0 : (0 : Fin (m + 1) → ℝ) ∈ interior L) :
    ∃ U : Finset (Fin (m + 1) → ℝ), (∀ u ∈ U, u ≠ 0) ∧
      (∀ v : Fin (m + 1) → ℝ, v ≠ 0 → ∃ u ∈ U,
        normalFace K v = normalFace K u ∧ normalFace L v = normalFace L u) ∧
      ∀ i, mixedVolume K L i = ∑ u ∈ U, pyramidConst u (j u) *
        binomLift m (support K u) (support L u)
          (fun i => mixedVolume (Fin.removeNth (j u) '' normalFace K u)
            (Fin.removeNth (j u) '' normalFace L u) i) i := by
  classical
  obtain ⟨cK, hcK, hKcK⟩ := exists_neg_smul_subset_of_mem_interior hK hK0
  obtain ⟨cL, hcL, hLcL⟩ := exists_neg_smul_subset_of_mem_interior hL hL0
  set c := min cK cL with hcdef
  have hc : 0 < c := lt_min hcK hcL
  have hKc : ∀ x ∈ K, -(c • x) ∈ K := fun x hx =>
    neg_smul_mem_of_le hK.isConvexBody.2.2 (interior_subset hK0) hcK hc.le (min_le_left _ _)
      hKcK hx
  have hLc : ∀ x ∈ L, -(c • x) ∈ L := fun x hx =>
    neg_smul_mem_of_le hL.isConvexBody.2.2 (interior_subset hL0) hcL hc.le (min_le_right _ _)
      hLcL hx
  have hspan : Submodule.span ℝ (K ∪ L) = ⊤ := by
    rw [eq_top_iff, ← span_eq_top_of_interior_nonempty hK.isConvexBody.2.2 hK.isConvexBody.1
      ⟨0, hK0⟩]
    exact Submodule.span_le.2 fun x hx => Submodule.subset_span (Or.inl hx)
  have hπ : ∀ (u : Fin (m + 1) → ℝ) (M : Set (Fin (m + 1) → ℝ)), IsPolytope M →
      IsPolytope (Fin.removeNth (j u) '' normalFace M u) := fun u M hM =>
    (isPolytope_normalFace hM u).image (LinearMap.funLeft ℝ ℝ (j u).succAbove)
  obtain ⟨U, hU0, hcov, hvol⟩ :=
    minkowski_succ_decomposition j hj hK hL (interior_subset hK0) (interior_subset hL0) hc hKc hLc
      hspan _ (fun _ i => mixedVolume_nonneg _ _ i)
      (fun u a b ha hb => volume_smul_add_smul_eq_mixedVolume (hπ u K hK) (hπ u L hL) ha hb)
  refine ⟨U, hU0, hcov, fun i => ?_⟩
  by_cases hi : i ≤ m + 1
  · have hV := mixedVolume_unique_of_interior hK hL ⟨0, hK0⟩ (fun i => ∑ u ∈ U,
      pyramidConst u (j u) * binomLift m (support K u) (support L u)
        (fun i => mixedVolume (Fin.removeNth (j u) '' normalFace K u)
          (Fin.removeNth (j u) '' normalFace L u) i) i)
      (fun a b ha hb => by
        show volume (a • K + b • L) = ENNReal.ofReal (binomForm (m + 1) _ a b)
        rw [hvol a b ha hb, binomForm_sum]
        congr 1
        exact Finset.sum_congr rfl fun u hu => (binomForm_const_mul _ _ _ _ _).symm) i hi
    exact hV.symm
  · rw [mixedVolume_eq_zero_of_lt (by omega)]
    symm
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [binomLift, mixedVolume_eq_zero_of_lt (n := m) (by omega),
      mixedVolume_eq_zero_of_lt (n := m) (by omega)]
    ring

/-- **[CP22, Lemma 6.3], for two strongly isomorphic polytopes**: if `K, L ⊂ ℝⁿ` are strongly
isomorphic polytopes with nonempty interior, then `V(K[n − i], L[i]) > 0` for every `i ≤ n`. By
induction on `n` through `mixedVolume_eq_sum_binomLift`: the term of a facet of `K` is positive.
[CP22] derives this from the monotonicity of mixed volumes, for any `m`-dimensional polytopes;
here the facets must have nonempty interiors, which strong isomorphism gives. -/
theorem mixedVolume_pos_of_stronglyIsomorphic : ∀ (n : ℕ) (K L : Set (Fin n → ℝ)),
    IsPolytope K → IsPolytope L → (interior K).Nonempty → (interior L).Nonempty →
    StronglyIsomorphic K L → ∀ i ≤ n, 0 < mixedVolume K L i := by
  intro n
  induction n with
  | zero =>
      intro K L hK hL hKi hLi _ i hi
      obtain ⟨x, hx⟩ := hK.isConvexBody.1
      obtain ⟨y, hy⟩ := hL.isConvexBody.1
      have hV := mixedVolume_unique_of_interior hK hL hKi (fun _ => 1) (fun a b _ _ => by
        have hmem : ∀ z : Fin 0 → ℝ, z ∈ a • K + b • L := fun z =>
          Subsingleton.elim (a • x + b • y) z ▸
            add_mem_add (smul_mem_smul_set (a := a) hx) (smul_mem_smul_set (a := b) hy)
        rw [eq_univ_of_forall hmem]
        simp [volume_pi])
      have h1 : (fun _ => (1 : ℝ)) i = mixedVolume K L i := hV i hi
      rw [← h1]
      exact zero_lt_one
  | succ m ih =>
      intro K L hK hL hKi hLi hKL i hi
      -- translate interior points to the origin
      obtain ⟨p, hp⟩ := hKi
      obtain ⟨q, hq⟩ := hLi
      set K1 : Set (Fin (m + 1) → ℝ) := K + {-p} with hK1def
      set L1 : Set (Fin (m + 1) → ℝ) := L + {-q} with hL1def
      have hK' : IsPolytope K1 := hK.add_singleton (-p)
      have hL' : IsPolytope L1 := hL.add_singleton (-q)
      have hK'0 : (0 : Fin (m + 1) → ℝ) ∈ interior K1 := zero_mem_interior_add_singleton hp
      have hL'0 : (0 : Fin (m + 1) → ℝ) ∈ interior L1 := zero_mem_interior_add_singleton hq
      have hKL' : StronglyIsomorphic K1 L1 := hKL.add_singleton (-p) (-q)
      rw [← mixedVolume_add_singleton hK hL (-p) (-q) i hi]
      -- the recursion
      have hjex : ∀ u : Fin (m + 1) → ℝ, u ≠ 0 → ∃ j, u j ≠ 0 := fun u hu => Function.ne_iff.mp hu
      choose! j hj using hjex
      obtain ⟨U, hU0, hcov, hrec⟩ := mixedVolume_eq_sum_binomLift j hj hK' hL' hK'0 hL'0
      -- a facet of `K1` gives a direction `u ∈ U`
      obtain ⟨uf, hufne, hufdim⟩ := exists_facet_of_mem_interior (Nat.succ_pos m) hK' hK'0
      obtain ⟨u, huU, huK, huL⟩ := hcov uf hufne
      have hu : u ≠ 0 := hU0 u huU
      have hKdim : Module.finrank ℝ (vectorSpan ℝ (normalFace K1 u)) = m := by
        rw [← huK]; exact hufdim
      have hLdim : Module.finrank ℝ (vectorSpan ℝ (normalFace L1 u)) = m := by
        rw [← hKL' u hu, ← huK]; exact hufdim
      -- the projected facets are strongly isomorphic `m`-dimensional polytopes
      obtain ⟨hWiso, hWKint, hWLint⟩ :=
        StronglyIsomorphic.facet_removeNth_image hKL' hK' hL' ⟨0, hK'0⟩ hKdim (hj u hu)
      have hπK : IsPolytope (Fin.removeNth (j u) '' normalFace K1 u) :=
        (isPolytope_normalFace hK' u).image (LinearMap.funLeft ℝ ℝ (j u).succAbove)
      have hπL : IsPolytope (Fin.removeNth (j u) '' normalFace L1 u) :=
        (isPolytope_normalFace hL' u).image (LinearMap.funLeft ℝ ℝ (j u).succAbove)
      set W : ℕ → ℝ := fun i => mixedVolume (Fin.removeNth (j u) '' normalFace K1 u)
        (Fin.removeNth (j u) '' normalFace L1 u) i with hWdef
      -- the mixed volumes of the projected facets are positive
      have hWpos : ∀ k ≤ m, 0 < W k := fun k hk => by
        have := ih _ _ hπK hπL hWKint hWLint hWiso k hk
        exact this
      -- the term of `u` is positive
      have hterm : 0 < pyramidConst u (j u) *
          binomLift m (support K1 u) (support L1 u) W i := by
        have hκ : 0 < pyramidConst u (j u) := pyramidConst_pos (hj u hu)
        have hKpos : 0 < support K1 u :=
          support_pos_of_mem_interior hK'.isConvexBody.2.1 hK'.isConvexBody.1 hK'0 hu
        have hLpos : 0 < support L1 u :=
          support_pos_of_mem_interior hL'.isConvexBody.2.1 hL'.isConvexBody.1 hL'0 hu
        refine mul_pos hκ ?_
        unfold binomLift
        rcases Nat.lt_or_ge i (m + 1) with hilt | hieq
        · have hcast : (0 : ℝ) < ((m + 1 - i : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < m + 1 - i)
          have h1 : 0 < ((m + 1 - i : ℕ) : ℝ) * support K1 u * W i :=
            mul_pos (mul_pos hcast hKpos) (hWpos i (by omega))
          have h2 : 0 ≤ (i : ℝ) * support L1 u * W (i - 1) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg i)
              (support_nonneg_of_zero_mem (interior_subset hL'0) u)) (mixedVolume_nonneg _ _ _)
          have hsum : 0 < ((m + 1 - i : ℕ) : ℝ) * support K1 u * W i +
              (i : ℝ) * support L1 u * W (i - 1) := by linarith
          exact div_pos hsum (by positivity)
        · have hieq' : i = m + 1 := by omega
          subst hieq'
          have hcast : ((m + 1 - (m + 1) : ℕ) : ℝ) = 0 := by simp
          rw [hcast]
          have hm1 : m + 1 - 1 = m := by omega
          rw [hm1]
          simp only [zero_mul, zero_add]
          exact div_pos (mul_pos (mul_pos (by positivity) hLpos) (hWpos m le_rfl)) (by positivity)
      -- it is at most the sum
      have hle : pyramidConst u (j u) * binomLift m (support K1 u) (support L1 u) W i ≤
          ∑ v ∈ U, pyramidConst v (j v) * binomLift m (support K1 v) (support L1 v)
            (fun k => mixedVolume (Fin.removeNth (j v) '' normalFace K1 v)
              (Fin.removeNth (j v) '' normalFace L1 v) k) i := by
        refine Finset.single_le_sum (s := U) (f := fun v => pyramidConst v (j v) *
          binomLift m (support K1 v) (support L1 v)
            (fun k => mixedVolume (Fin.removeNth (j v) '' normalFace K1 v)
              (Fin.removeNth (j v) '' normalFace L1 v) k) i) ?_ huU
        intro v hv
        exact mul_nonneg (pyramidConst_pos (hj v (hU0 v hv))).le
          (binomLift_nonneg (support_nonneg_of_zero_mem (interior_subset hK'0) v)
            (support_nonneg_of_zero_mem (interior_subset hL'0) v)
            (fun k => mixedVolume_nonneg _ _ k) i)
      rw [hrec i]
      exact lt_of_lt_of_le hterm hle

end PosetSharedMiddle
