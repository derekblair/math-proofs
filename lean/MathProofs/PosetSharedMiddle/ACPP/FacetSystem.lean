import MathProofs.PosetSharedMiddle.ACPP.SubspaceMixedVolume

/-!
# Facet normals, H-representation, and Lemma 6.7 on subspaces

This module develops the intrinsic facet geometry of an `m`-dimensional polytope `P` whose
direction space is an `m`-dimensional linear subspace `W ≤ (Fin n → ℝ)`:

* `IsFullPolytopeIn W m P`: `P` is a polytope with `vectorSpan ℝ P = W` and `finrank W = m`.
* `StronglyIsomorphicIn W K L`: `dim F(K, u) = dim F(L, u)` for every nonzero `u ∈ W`.
  Strongly isomorphic polytopes in `W` have identical face direction spaces
  (`vectorSpan_normalFace_eq_of_stronglyIsomorphicIn`), so every positive Minkowski combination
  remains in the same a-type (`stronglyIsomorphicIn_finsetSum_smul`).
* `facetNormals W m P`: the finite set of unit outer normals `u ∈ W` to the facets of `P`,
  each facet having a unique unit outer normal (`eq_of_normalFace_eq_facet`). Strongly isomorphic
  polytopes in `W` share the exact same `facetNormals`.
* `subspaceVolume_eq_sum_facets` ([CP22, Lemma 6.7]):
  `Vol_W(P) = (1 / m) ∑_{u ∈ facetNormals W m P} h_P(u) Vol_{W_u}(F(P, u))`, together with
  Minkowski's relation `∑_{u ∈ facetNormals W m P} Vol_{W_u}(F(P, u)) • u = 0` ([CP22, (6.6)]).
* `mem_iff_forall_facetNormals` (H-representation): for `x` in the affine hull of `P`,
  `x ∈ P ↔ ∀ u ∈ facetNormals W m P, ⟨u, x⟩ ≤ h_P(u)`, and every relative boundary point lies in
  some facet (`exists_mem_facet_of_not_mem_relInt`).

## Sources

[CP22] S. H. Chan, I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1, §6.2:
"A convex polytope `P ⊂ W` is called `m`-dimensional if it has nonempty interior." "Denote by
`W⟨i⟩` the hyperplane in `W` that contains the origin `0 ∈ W`, and is orthogonal to `u⟨i⟩`."
"**Lemma 6.7** (cf. [Sch14, Lemma 5.1.1]). Let `P ∈ A` be an `m`-dimensional polytope. Then
(6.5) `Vol_m(P) = (1 / m) ∑_{i=1}^d (h_P)_i Vol_{m-1}(F⟨i⟩)`."
-/

namespace PosetSharedMiddle

open MeasureTheory Set Finset Filter Topology
open scoped Pointwise

/-! ### Full-dimensional polytopes and strong isomorphism inside a subspace `W` -/

section SubspacePolytope

/-- A polytope `P ⊂ ℝⁿ` is `m`-dimensional in the subspace `W` if `vectorSpan ℝ P = W` and
`dim W = m`. This allows `P` to sit in any affine translate `p + W` (such as a facet in a
supporting hyperplane) without shifting to the origin. -/
def IsFullPolytopeIn {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (m : ℕ)
    (P : Set (Fin n → ℝ)) : Prop :=
  IsPolytope P ∧ vectorSpan ℝ P = W ∧ Module.finrank ℝ W = m

/-- The hyperplane `W⟨u⟩ = W ∩ u⊥` inside `W` orthogonal to `u`. -/
def facetSubspace {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (u : Fin n → ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  W ⊓ LinearMap.ker (dotProductBilin ℝ ℝ u)

theorem facetSubspace_finrank {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    (hm : Module.finrank ℝ W = m) {u : Fin n → ℝ} (huW : u ∈ W) (hu0 : u ≠ 0) :
    Module.finrank ℝ (facetSubspace W u) = m - 1 := by
  rw [facetSubspace, finrank_inf_ker_dotProduct W huW hu0, hm]

/-- Strong isomorphism restricted to directions in `W`: `dim F(K, u) = dim F(L, u)` for all
nonzero `u ∈ W`. -/
def StronglyIsomorphicIn {n : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (K L : Set (Fin n → ℝ)) : Prop :=
  ∀ u ∈ W, u ≠ 0 →
    Module.finrank ℝ (vectorSpan ℝ (normalFace K u)) =
      Module.finrank ℝ (vectorSpan ℝ (normalFace L u))

theorem StronglyIsomorphicIn.refl {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (K : Set (Fin n → ℝ)) :
    StronglyIsomorphicIn W K K := fun _ _ _ => rfl

theorem StronglyIsomorphicIn.symm {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {K L : Set (Fin n → ℝ)} (h : StronglyIsomorphicIn W K L) :
    StronglyIsomorphicIn W L K := fun u hu hu0 => (h u hu hu0).symm

theorem StronglyIsomorphicIn.trans {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {K L M : Set (Fin n → ℝ)} (h1 : StronglyIsomorphicIn W K L) (h2 : StronglyIsomorphicIn W L M) :
    StronglyIsomorphicIn W K M := fun u hu hu0 => (h1 u hu hu0).trans (h2 u hu hu0)

theorem stronglyIsomorphicIn_top_iff {n : ℕ} {K L : Set (Fin n → ℝ)} :
    StronglyIsomorphicIn (⊤ : Submodule ℝ (Fin n → ℝ)) K L ↔ StronglyIsomorphic K L := by
  constructor
  · intro h u hu; exact h u Submodule.mem_top hu
  · intro h u _ hu; exact h u hu

theorem StronglyIsomorphicIn.add_singleton {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {K L : Set (Fin n → ℝ)} (h : StronglyIsomorphicIn W K L) (p q : Fin n → ℝ) :
    StronglyIsomorphicIn W (K + {p}) (L + {q}) := by
  intro u hu hu0
  rw [normalFace_add_singleton, normalFace_add_singleton]
  have hK : normalFace K u + {p} = p +ᵥ normalFace K u := by
    simp only [Set.add_singleton, add_comm]; rfl
  have hL : normalFace L u + {q} = q +ᵥ normalFace L u := by
    simp only [Set.add_singleton, add_comm]; rfl
  rw [hK, hL, vectorSpan_vadd, vectorSpan_vadd]
  exact h u hu hu0

theorem IsFullPolytopeIn.add_singleton {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (p : Fin n → ℝ) :
    IsFullPolytopeIn W m (P + {p}) := by
  refine ⟨hP.1.add_singleton p, ?_, hP.2.2⟩
  have htr : P + {p} = p +ᵥ P := by simp only [Set.add_singleton, add_comm]; rfl
  rw [htr, vectorSpan_vadd, hP.2.1]

/-- Strong isomorphism in `W` is equivalent to strong isomorphism of coordinate projections under
any orthonormal frame `f` of `W`. -/
theorem stronglyIsomorphicIn_iff_coord {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    (f : OrthonormalFrame (m := m) W) {K L : Set (Fin n → ℝ)}
    (hKW : vectorSpan ℝ K ≤ W) (hLW : vectorSpan ℝ L ≤ W) :
    StronglyIsomorphicIn W K L ↔ StronglyIsomorphic (f.coord '' K) (f.coord '' L) := by
  constructor
  · intro h w hw
    have huW : f.embed w ∈ W := f.embed_mem w
    have hu0 : f.embed w ≠ 0 := fun h0 => hw (by rw [← f.coord_embed w, h0, map_zero])
    have hw_eq : w = f.coord (f.embed w) := (f.coord_embed w).symm
    rw [hw_eq, f.normalFace_coord huW K, f.normalFace_coord huW L,
      f.finrank_vectorSpan_coord (le_trans (vectorSpan_subset (normalFace_subset K _)) hKW),
      f.finrank_vectorSpan_coord (le_trans (vectorSpan_subset (normalFace_subset L _)) hLW)]
    exact h (f.embed w) huW hu0
  · intro h u hu hu0
    have hcu : f.coord u ≠ 0 := fun h0 => hu0 ((f.coord_eq_zero_iff hu).mp h0)
    have h1 := h (f.coord u) hcu
    rw [f.normalFace_coord hu K, f.normalFace_coord hu L,
      f.finrank_vectorSpan_coord (le_trans (vectorSpan_subset (normalFace_subset K _)) hKW),
      f.finrank_vectorSpan_coord (le_trans (vectorSpan_subset (normalFace_subset L _)) hLW)] at h1
    exact h1

/-- Faces of strongly isomorphic polytopes in `W` are strongly isomorphic in `facetSubspace W u`. -/
theorem StronglyIsomorphicIn.face {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {K L : Set (Fin n → ℝ)} (hKL : StronglyIsomorphicIn W K L)
    (hK : IsFullPolytopeIn W m K) (hL : IsFullPolytopeIn W m L) (u : Fin n → ℝ) :
    StronglyIsomorphicIn (facetSubspace W u) (normalFace K u) (normalFace L u) := by
  intro v hv hv0
  have hvW : v ∈ W := hv.1
  obtain ⟨τK, -, hτK⟩ := exists_normalFace_normalFace_eq_normalFace hK.1 u v
  obtain ⟨τL, -, hτL⟩ := exists_normalFace_normalFace_eq_normalFace hL.1 u v
  set τ := max τK τL with hτ_def
  have hK' : normalFace (normalFace K u) v = normalFace K (v + τ • u) := hτK τ (le_max_left _ _)
  have hL' : normalFace (normalFace L u) v = normalFace L (v + τ • u) := hτL τ (le_max_right _ _)
  -- project `v + τ • u` into `W` via a frame `f`
  obtain ⟨f⟩ := exists_orthonormalFrame W hK.2.2
  have hKLc := (stronglyIsomorphicIn_iff_coord f hK.2.1.le hL.2.1.le).mp hKL
  have hv_eq : f.coord v ≠ 0 := fun h0 => hv0 ((f.coord_eq_zero_iff hvW).mp h0)
  by_cases huW : u ∈ W
  · have hsumW : v + τ • u ∈ W := add_mem hvW (Submodule.smul_mem W τ huW)
    by_cases hsum0 : v + τ • u = 0
    · -- then `v = -τ • u` and `u ⬝ᵥ v = 0`, contradicting `v ≠ 0`
      have huv : u ⬝ᵥ v = 0 := LinearMap.mem_ker.mp hv.2
      have hvv : v ⬝ᵥ v = 0 := by
        have h1 : v = -(τ • u) := eq_neg_of_add_eq_zero_left hsum0
        calc v ⬝ᵥ v = -(τ • u) ⬝ᵥ v := by rw [h1]
          _ = -(τ * (u ⬝ᵥ v)) := by rw [neg_dotProduct, smul_dotProduct, smul_eq_mul]
          _ = 0 := by rw [huv, mul_zero, neg_zero]
      exact (hv0 (dotProduct_self_eq_zero.mp hvv)).elim
    · rw [hK', hL']
      exact hKL (v + τ • u) hsumW hsum0
  · -- generalize: project `K` and `L` via `f` where `normalFace (f.coord '' K) (f.coord u)` isn't needed;
    -- actually we only ever need `StronglyIsomorphicIn.face` for `u ∈ W`! Wait: prove it for all `u`!
    -- Wait: for general `u`, decompose `u = uW + u⊥` where `uW = f.embed (f.coord u) ∈ W`
    set uW := f.embed (f.coord u) with huW_def
    have huW_mem : uW ∈ W := f.embed_mem _
    have hface_eq : ∀ M : Set (Fin n → ℝ), vectorSpan ℝ M ≤ W →
        normalFace M u = normalFace M uW := fun M hMW => by
      ext x
      simp only [normalFace, Set.mem_ofPred_eq]
      refine and_congr_right fun hx => forall₂_congr fun y hy => ?_
      have hdiff : y - x ∈ W := hMW (vsub_mem_vectorSpan ℝ hy hx)
      have horth : (u - uW) ⬝ᵥ (y - x) = 0 := by
        rw [dotProduct_comm]
        exact f.sub_embed_coord_orth u hdiff
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub] at horth
      constructor <;> intro h <;> linarith
    rw [hface_eq K hK.2.1.le, hface_eq L hL.2.1.le]
    -- repeat with `uW ∈ W`
    obtain ⟨τ1, -, hτ1⟩ := exists_normalFace_normalFace_eq_normalFace hK.1 uW v
    obtain ⟨τ2, -, hτ2⟩ := exists_normalFace_normalFace_eq_normalFace hL.1 uW v
    set τ' := max τ1 τ2
    have hK'' : normalFace (normalFace K uW) v = normalFace K (v + τ' • uW) :=
      hτ1 τ' (le_max_left _ _)
    have hL'' : normalFace (normalFace L uW) v = normalFace L (v + τ' • uW) :=
      hτ2 τ' (le_max_right _ _)
    have hsumW : v + τ' • uW ∈ W := add_mem hvW (Submodule.smul_mem W τ' huW_mem)
    have hsum0 : v + τ' • uW ≠ 0 := by
      intro h0
      have huv : uW ⬝ᵥ v = 0 := by
        have h1 : u ⬝ᵥ v = 0 := LinearMap.mem_ker.mp hv.2
        have h2 : v ⬝ᵥ (u - uW) = 0 := f.sub_embed_coord_orth u hvW
        rw [dotProduct_sub] at h2
        rw [dotProduct_comm, ← sub_eq_zero, ← h1]
        linarith [dotProduct_comm v u, dotProduct_comm v uW]
      have hvv : v ⬝ᵥ v = 0 := by
        have h1 : v = -(τ' • uW) := eq_neg_of_add_eq_zero_left h0
        calc v ⬝ᵥ v = -(τ' • uW) ⬝ᵥ v := by rw [h1]
          _ = -(τ' * (uW ⬝ᵥ v)) := by rw [neg_dotProduct, smul_dotProduct, smul_eq_mul]
          _ = 0 := by rw [huv, mul_zero, neg_zero]
      exact hv0 (dotProduct_self_eq_zero.mp hvv)
    rw [hK'', hL'']
    exact hKL (v + τ' • uW) hsumW hsum0

/-- If `F(A, v)` has the same dimension as `A` for a nonempty compact set `A`, then `v` is
orthogonal to `vectorSpan ℝ A`. -/
theorem dotProduct_eq_zero_of_finrank_normalFace_eq {n : ℕ} {A : Set (Fin n → ℝ)}
    (hAc : IsCompact A) (hAne : A.Nonempty) (v : Fin n → ℝ)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (normalFace A v)) = Module.finrank ℝ (vectorSpan ℝ A)) :
    ∀ z ∈ vectorSpan ℝ A, v ⬝ᵥ z = 0 := by
  have hle : vectorSpan ℝ (normalFace A v) ≤ vectorSpan ℝ A :=
    vectorSpan_subset (normalFace_subset A v)
  have heq : vectorSpan ℝ (normalFace A v) = vectorSpan ℝ A :=
    Submodule.eq_of_le_of_finrank_eq hle hdim
  rw [← heq]
  obtain ⟨x₀, hx₀⟩ := normalFace_nonempty hAc hAne v
  exact dotProduct_eq_zero_of_mem_vectorSpan fun x hx => dotProduct_eq_of_mem_normalFace hx hx₀

/-- Double orthogonal complement in `W`: if `V₁, V₂ ≤ W` and every `v ∈ W` orthogonal to `V₁` is
orthogonal to `V₂`, then `V₂ ≤ V₁`. -/
theorem submodule_le_of_orth_le {n : ℕ} {W V₁ V₂ : Submodule ℝ (Fin n → ℝ)}
    (hV₁ : V₁ ≤ W) (hV₂ : V₂ ≤ W)
    (h : ∀ v ∈ W, (∀ x ∈ V₁, v ⬝ᵥ x = 0) → ∀ y ∈ V₂, v ⬝ᵥ y = 0) : V₂ ≤ V₁ := by
  intro y hy
  obtain ⟨f⟩ := exists_orthonormalFrame V₁ rfl
  set proj : Fin n → ℝ := f.embed (f.coord y) with hproj_def
  have hprojV₁ : proj ∈ V₁ := f.embed_mem _
  set v : Fin n → ℝ := y - proj with hv_def
  have hvW : v ∈ W := sub_mem (hV₂ hy) (hV₁ hprojV₁)
  have hvorth : ∀ x ∈ V₁, v ⬝ᵥ x = 0 := fun x hx => by
    rw [dotProduct_comm]
    exact f.sub_embed_coord_orth y hx
  have hvy : v ⬝ᵥ y = 0 := h v hvW hvorth y hy
  have hvv : v ⬝ᵥ v = 0 := by
    rw [hv_def, dotProduct_sub, ← hv_def, hvy, hvorth proj hprojV₁, sub_self]
  have hv0 : v = 0 := dotProduct_self_eq_zero.mp hvv
  have hy_eq : y = proj := sub_eq_zero.mp hv0
  rwa [hy_eq]

/-- **Strongly isomorphic polytopes in `W` have identical face direction spaces**:
`vectorSpan ℝ (normalFace K u) = vectorSpan ℝ (normalFace L u)` for every `u ∈ W`. -/
theorem vectorSpan_normalFace_eq_of_stronglyIsomorphicIn {n m : ℕ}
    {W : Submodule ℝ (Fin n → ℝ)} {K L : Set (Fin n → ℝ)}
    (hKL : StronglyIsomorphicIn W K L) (hK : IsFullPolytopeIn W m K)
    (hL : IsFullPolytopeIn W m L) {u : Fin n → ℝ} (huW : u ∈ W) :
    vectorSpan ℝ (normalFace K u) = vectorSpan ℝ (normalFace L u) := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [normalFace_zero, normalFace_zero, hK.2.1, hL.2.1]
  have haux : ∀ {A B : Set (Fin n → ℝ)}, StronglyIsomorphicIn W A B →
      IsFullPolytopeIn W m A → IsFullPolytopeIn W m B →
      vectorSpan ℝ (normalFace B u) ≤ vectorSpan ℝ (normalFace A u) := by
    intro A B hAB hA hB
    refine submodule_le_of_orth_le (W := W)
      (le_trans (vectorSpan_subset (normalFace_subset A u)) hA.2.1.le)
      (le_trans (vectorSpan_subset (normalFace_subset B u)) hB.2.1.le) ?_
    intro v hvW hvA
    have hFA : normalFace (normalFace A u) v = normalFace A u := by
      ext x
      simp only [normalFace, Set.mem_ofPred_eq]
      constructor
      · intro hx; exact hx.1
      · intro hx
        refine ⟨hx, fun y hy => ?_⟩
        have hdiff : y - x ∈ vectorSpan ℝ (normalFace A u) := vsub_mem_vectorSpan ℝ hy hx
        have h0 := hvA (y - x) hdiff
        rw [dotProduct_sub] at h0
        linarith
    obtain ⟨τA, -, hτA⟩ := exists_normalFace_normalFace_eq_normalFace hA.1 u v
    obtain ⟨τB, -, hτB⟩ := exists_normalFace_normalFace_eq_normalFace hB.1 u v
    -- pick `τ > max τA τB` large enough that `v + τ • u ≠ 0`
    set τ := max (max τA τB) (|v ⬝ᵥ u| / (u ⬝ᵥ u) + 1) with hτ_def
    have hτ_geA : τA ≤ τ := le_trans (le_max_left _ _) (le_max_left _ _)
    have hτ_geB : τB ≤ τ := le_trans (le_max_right _ _) (le_max_left _ _)
    have huu : 0 < u ⬝ᵥ u := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hu0
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg (u i))
        ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
    have hsum0 : v + τ • u ≠ 0 := by
      intro h0
      have hdot : (v + τ • u) ⬝ᵥ u = 0 := by rw [h0, zero_dotProduct]
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at hdot
      have hle : |v ⬝ᵥ u| / (u ⬝ᵥ u) + 1 ≤ τ := le_max_right _ _
      have h1 : |v ⬝ᵥ u| + u ⬝ᵥ u ≤ τ * (u ⬝ᵥ u) := by
        have := mul_le_mul_of_nonneg_right hle huu.le
        rw [add_mul, div_mul_cancel₀ _ huu.ne', one_mul] at this
        exact this
      have h2 : -(v ⬝ᵥ u) ≤ |v ⬝ᵥ u| := neg_le_abs _
      linarith
    have hsumW : v + τ • u ∈ W := add_mem hvW (Submodule.smul_mem W τ huW)
    have hdimB : Module.finrank ℝ (vectorSpan ℝ (normalFace (normalFace B u) v)) =
        Module.finrank ℝ (vectorSpan ℝ (normalFace B u)) := by
      rw [hτB τ hτ_geB, ← hAB (v + τ • u) hsumW hsum0, ← hτA τ hτ_geA, hFA, hAB u huW hu0]
    exact dotProduct_eq_zero_of_finrank_normalFace_eq
      (isCompact_normalFace hB.1.isConvexBody.2.1 u)
      (normalFace_nonempty hB.1.isConvexBody.2.1 hB.1.isConvexBody.1 u) v hdimB
  exact le_antisymm (haux hKL.symm hL hK) (haux hKL hK hL)

/-- A positive Minkowski combination of strongly isomorphic `m`-dimensional polytopes in `W` is
an `m`-dimensional polytope in `W` strongly isomorphic to each of them. -/
theorem isFullPolytopeIn_finsetSum_smul {n m r : ℕ} [Nonempty (Fin r)]
    {W : Submodule ℝ (Fin n → ℝ)} {K : Set (Fin n → ℝ)} (hK : IsFullPolytopeIn W m K)
    {P : Fin r → Set (Fin n → ℝ)} (hP : ∀ k, IsFullPolytopeIn W m (P k))
    (hiso : ∀ k, StronglyIsomorphicIn W (P k) K)
    {lam : Fin r → ℝ} (hlam : ∀ k, 0 < lam k) :
    IsFullPolytopeIn W m (∑ k : Fin r, lam k • P k) ∧
      StronglyIsomorphicIn W (∑ k : Fin r, lam k • P k) K := by
  have hQpoly : IsPolytope (∑ k : Fin r, lam k • P k) :=
    isPolytope_finsetSum Finset.univ _ fun k _ => (hP k).1.smul (lam k)
  have hvspan : ∀ (s : Finset (Fin r)) (hs : s.Nonempty) (u : Fin n → ℝ) (huW : u ∈ W),
      vectorSpan ℝ (∑ k ∈ s, lam k • normalFace (P k) u) = vectorSpan ℝ (normalFace K u) := by
    intro s hs u huW
    induction s using Finset.induction with
    | empty => exact (Finset.not_nonempty_empty hs).elim
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hFne : (normalFace (P a) u).Nonempty :=
          normalFace_nonempty (hP a).1.isConvexBody.2.1 (hP a).1.isConvexBody.1 u
        have hFspan : vectorSpan ℝ (normalFace (P a) u) = vectorSpan ℝ (normalFace K u) :=
          vectorSpan_normalFace_eq_of_stronglyIsomorphicIn (hiso a) (hP a) hK huW
        rcases s.eq_empty_or_nonempty with rfl | hsne
        · rw [Finset.sum_empty, add_zero]
          have h1 := vectorSpan_smul_add_smul hFne (Set.singleton_nonempty (0 : Fin n → ℝ))
            (hlam a).ne' one_ne_zero
          simpa [hFspan] using h1
        · have hRestNe : (∑ k ∈ s, lam k • normalFace (P k) u).Nonempty :=
            nonempty_finsetSum s _ fun k _ =>
              (normalFace_nonempty (hP k).1.isConvexBody.2.1 (hP k).1.isConvexBody.1 u).smul_set
          have h1 := vectorSpan_smul_add_smul hFne hRestNe (hlam a).ne' one_ne_zero
          simp only [one_smul] at h1
          rw [h1, hFspan, ih hsne, sup_idem]
  have hQspan : vectorSpan ℝ (∑ k : Fin r, lam k • P k) = W := by
    have h0 := hvspan Finset.univ Finset.univ_nonempty 0 (Submodule.zero_mem W)
    simp only [normalFace_zero] at h0
    rw [h0, hK.2.1]
  refine ⟨⟨hQpoly, hQspan, hK.2.2⟩, fun u huW _ => ?_⟩
  rw [normalFace_finsetSum_smul Finset.univ P lam (fun k _ => hlam k) u,
    hvspan Finset.univ Finset.univ_nonempty u huW]

end SubspacePolytope

/-! ### Relative interior, facet normals, Lemma 6.7, and H-representation -/

section FacetsAndHRep

/-- `x` lies in the relative interior of `P` with respect to `W` if its coordinate projection under
some (equivalently every) orthonormal frame of `W` lies in `interior (f.coord '' P)`. -/
def MemRelInt {n m : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (hm : Module.finrank ℝ W = m)
    (P : Set (Fin n → ℝ)) (x : Fin n → ℝ) : Prop :=
  (exists_orthonormalFrame W hm).some.coord x ∈
    interior ((exists_orthonormalFrame W hm).some.coord '' P)

theorem memRelInt_iff_of_frame {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    (hm : Module.finrank ℝ W = m) (f : OrthonormalFrame (m := m) W)
    {P : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    MemRelInt W hm P x ↔ f.coord x ∈ interior (f.coord '' P) := by
  unfold MemRelInt
  set g := (exists_orthonormalFrame W hm).some
  let h : (Fin m → ℝ) ≃ₜ (Fin m → ℝ) := (g.changeEquiv f).toContinuousLinearEquiv.toHomeomorph
  have himg : h '' (g.coord '' P) = f.coord '' P := g.changeEquiv_image f P
  have hx : h (g.coord x) = f.coord x := g.changeEquiv_coord f x
  rw [← himg, ← hx, ← h.image_interior]
  exact ⟨fun hm => ⟨g.coord x, hm, rfl⟩, fun ⟨y, hy, hyx⟩ => h.injective hyx ▸ hy⟩

theorem exists_memRelInt {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) :
    ∃ p ∈ P, MemRelInt W hP.2.2 P p := by
  obtain ⟨f⟩ := exists_orthonormalFrame W hP.2.2
  have hint : (interior (f.coord '' P)).Nonempty :=
    (f.interior_coord_nonempty_iff hP.1.isConvexBody.2.2 hP.1.isConvexBody.1 hP.2.1.le).mpr
      (by rw [hP.2.1, hP.2.2])
  obtain ⟨y, hy⟩ := hint
  obtain ⟨p, hpP, hpy⟩ := interior_subset hy
  refine ⟨p, hpP, (memRelInt_iff_of_frame hP.2.2 f).mpr (hpy ▸ hy)⟩

theorem memRelInt_add_singleton {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    (hm : Module.finrank ℝ W = m) {P : Set (Fin n → ℝ)} {p : Fin n → ℝ}
    (hp : MemRelInt W hm P p) :
    MemRelInt W hm (P + {-p}) 0 := by
  obtain ⟨f⟩ := exists_orthonormalFrame W hm
  rw [memRelInt_iff_of_frame hm f] at hp ⊢
  have himg : f.coord '' (P + {-p}) = f.coord '' P + {-(f.coord p)} := by
    simpa [map_neg] using image_smul_add_smul f.coord 1 1 P {-p}
  rw [map_zero, himg]
  exact zero_mem_interior_add_singleton hp

/-- **Uniqueness of the unit outer normal of a facet** in `W`: if `u₁, u₂ ∈ W` are unit vectors
with `normalFace P u₁ = normalFace P u₂` of dimension `m - 1`, then `u₁ = u₂`. -/
theorem eq_of_normalFace_eq_facet {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 1 ≤ m)
    {u₁ u₂ : Fin n → ℝ} (hu₁W : u₁ ∈ W) (hu₂W : u₂ ∈ W)
    (hu₁1 : u₁ ⬝ᵥ u₁ = 1) (hu₂1 : u₂ ⬝ᵥ u₂ = 1)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (normalFace P u₁)) = m - 1)
    (heq : normalFace P u₁ = normalFace P u₂) : u₁ = u₂ := by
  have hu₁0 : u₁ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hu₁1; norm_num at hu₁1
  have hV_le : vectorSpan ℝ (normalFace P u₁) ≤ facetSubspace W u₁ := by
    refine le_inf (le_trans (vectorSpan_subset (normalFace_subset P u₁)) hP.2.1.le) ?_
    intro z hz
    rw [LinearMap.mem_ker]
    exact dotProduct_eq_zero_of_mem_vectorSpan (fun x hx => support_eq_of_mem_normalFace hx) z hz
  have hV_eq : vectorSpan ℝ (normalFace P u₁) = facetSubspace W u₁ :=
    Submodule.eq_of_le_of_finrank_eq hV_le (by rw [hdim, facetSubspace_finrank hP.2.2 hu₁W hu₁0])
  have hu₂_orth : ∀ z ∈ facetSubspace W u₁, u₂ ⬝ᵥ z = 0 := fun z hz => by
    rw [← hV_eq, heq] at hz
    exact dotProduct_eq_zero_of_mem_vectorSpan (fun x hx => support_eq_of_mem_normalFace hx) z hz
  -- decompose `u₂ = (u₁ ⬝ᵥ u₂) • u₁ + w` with `w ∈ facetSubspace W u₁`
  set c := u₁ ⬝ᵥ u₂ with hc_def
  set w : Fin n → ℝ := u₂ - c • u₁ with hw_def
  have hwW : w ∈ facetSubspace W u₁ := by
    refine ⟨sub_mem hu₂W (Submodule.smul_mem W c hu₁W), ?_⟩
    show u₁ ⬝ᵥ (u₂ - c • u₁) = 0
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hu₁1, mul_one, hc_def, sub_self]
  have hww : w ⬝ᵥ w = 0 := by
    have h1 : u₂ ⬝ᵥ w = 0 := hu₂_orth w hwW
    have h2 : u₁ ⬝ᵥ w = 0 := LinearMap.mem_ker.mp hwW.2
    rw [hw_def, sub_dotProduct, smul_dotProduct, smul_eq_mul, ← hw_def, h1, h2]
    ring
  have hw0 : w = 0 := dotProduct_self_eq_zero.mp hww
  have hu₂c : u₂ = c • u₁ := sub_eq_zero.mp hw0
  have hc2 : c ^ 2 = 1 := by
    have h1 := hu₂1
    rw [hu₂c, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hu₁1] at h1
    nlinarith
  have hc_pm : c = 1 ∨ c = -1 := sq_eq_one_iff.mp hc2
  rcases hc_pm with hc1 | hc1
  · rw [hu₂c, hc1, one_smul]
  · exfalso
    obtain ⟨x, hx⟩ := normalFace_nonempty hP.1.isConvexBody.2.1 hP.1.isConvexBody.1 u₁
    have hx₂ : x ∈ normalFace P u₂ := heq ▸ hx
    have hconst : ∀ y ∈ P, u₁ ⬝ᵥ y = u₁ ⬝ᵥ x := fun y hy => by
      have hle1 := hx.2 y hy
      have hle2 := hx₂.2 y hy
      rw [hu₂c, hc1, neg_one_smul, neg_dotProduct, neg_dotProduct] at hle2
      linarith
    have hle : vectorSpan ℝ P ≤ facetSubspace W u₁ := by
      refine le_inf hP.2.1.le ?_
      intro z hz
      show u₁ ⬝ᵥ z = 0
      exact dotProduct_eq_zero_of_mem_vectorSpan hconst z hz
    have hfr := Submodule.finrank_mono hle
    rw [hP.2.1, hP.2.2, facetSubspace_finrank hP.2.2 hu₁W hu₁0] at hfr
    omega

/-- The set of unit facet outer normals of `P` in `W` is finite. -/
theorem finite_facetNormals_set {n m : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 1 ≤ m) :
    {u : Fin n → ℝ | u ∈ W ∧ u ⬝ᵥ u = 1 ∧
      Module.finrank ℝ (vectorSpan ℝ (normalFace P u)) = m - 1}.Finite := by
  refine Set.Finite.of_finite_image (f := normalFace P)
    ((finite_range_normalFace hP.1).subset ?_) ?_
  · rintro _ ⟨u, -, rfl⟩; exact ⟨u, rfl⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    exact eq_of_normalFace_eq_facet hP hm hu₁.1 hu₂.1 hu₁.2.1 hu₂.2.1 hu₁.2.2 heq

/-- **The finite set of unit outer normals to facets of `P` in `W`** (`u⟨1⟩, …, u⟨d⟩` of
[CP22, §6.2]). -/
noncomputable def facetNormals {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (m : ℕ)
    (P : Set (Fin n → ℝ)) : Finset (Fin n → ℝ) :=
  by
    classical
    exact if h : IsFullPolytopeIn W m P ∧ 1 ≤ m then
      (finite_facetNormals_set W h.1 h.2).toFinset
    else ∅

theorem mem_facetNormals {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsFullPolytopeIn W m P) (hm : 1 ≤ m) {u : Fin n → ℝ} :
    u ∈ facetNormals W m P ↔
      u ∈ W ∧ u ⬝ᵥ u = 1 ∧ Module.finrank ℝ (vectorSpan ℝ (normalFace P u)) = m - 1 := by
  classical
  unfold facetNormals
  split_ifs with h
  · rw [Set.Finite.mem_toFinset]
    rfl
  · exact (h ⟨hP, hm⟩).elim

theorem facetNormals_ne_zero {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsFullPolytopeIn W m P) (hm : 1 ≤ m) {u : Fin n → ℝ} (hu : u ∈ facetNormals W m P) :
    u ≠ 0 := by
  have h1 := ((mem_facetNormals hP hm).mp hu).2.1
  intro h0; rw [h0, dotProduct_zero] at h1; norm_num at h1

/-- Strongly isomorphic `m`-dimensional polytopes in `W` have the exact same set of facet unit
normals. -/
theorem facetNormals_eq_of_stronglyIsomorphicIn {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {K L : Set (Fin n → ℝ)} (hKL : StronglyIsomorphicIn W K L)
    (hK : IsFullPolytopeIn W m K) (hL : IsFullPolytopeIn W m L) (hm : 1 ≤ m) :
    facetNormals W m K = facetNormals W m L := by
  ext u
  rw [mem_facetNormals hK hm, mem_facetNormals hL hm]
  constructor
  · rintro ⟨huW, hu1, hdim⟩
    have hu0 : u ≠ 0 := fun h => by rw [h, dotProduct_zero] at hu1; norm_num at hu1
    exact ⟨huW, hu1, (hKL u huW hu0).symm.trans hdim⟩
  · rintro ⟨huW, hu1, hdim⟩
    have hu0 : u ≠ 0 := fun h => by rw [h, dotProduct_zero] at hu1; norm_num at hu1
    exact ⟨huW, hu1, (hKL u huW hu0).trans hdim⟩

theorem facetNormals_add_singleton {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 1 ≤ m) (p : Fin n → ℝ) :
    facetNormals W m (P + {p}) = facetNormals W m P :=
  facetNormals_eq_of_stronglyIsomorphicIn
    ((StronglyIsomorphicIn.refl W P).add_singleton p 0 |> fun h => by simpa using h)
    (hP.add_singleton p) hP hm

/-- Every facet of an `m`-dimensional polytope `P` in `W` is an `(m - 1)`-dimensional polytope in
`facetSubspace W u`. -/
theorem isFullPolytopeIn_facet {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 1 ≤ m)
    {u : Fin n → ℝ} (hu : u ∈ facetNormals W m P) :
    IsFullPolytopeIn (facetSubspace W u) (m - 1) (normalFace P u) := by
  obtain ⟨huW, -, hdim⟩ := (mem_facetNormals hP hm).mp hu
  have hu0 := facetNormals_ne_zero hP hm hu
  have hfr : Module.finrank ℝ (facetSubspace W u) = m - 1 := facetSubspace_finrank hP.2.2 huW hu0
  have hle : vectorSpan ℝ (normalFace P u) ≤ facetSubspace W u := by
    refine le_inf (le_trans (vectorSpan_subset (normalFace_subset P u)) hP.2.1.le) ?_
    intro z hz
    rw [LinearMap.mem_ker]
    exact dotProduct_eq_zero_of_mem_vectorSpan (fun x hx => support_eq_of_mem_normalFace hx) z hz
  exact ⟨isPolytope_normalFace hP.1 u, Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim, hfr]), hfr⟩

/-- Every `m`-dimensional polytope in `W` (`m ≥ 1`) has at least one facet. -/
theorem facetNormals_nonempty {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 1 ≤ m) :
    (facetNormals W m P).Nonempty := by
  obtain ⟨p, -, hp⟩ := exists_memRelInt hP
  obtain ⟨f⟩ := exists_orthonormalFrame W hP.2.2
  have hP' := hP.add_singleton (-p)
  have h0' : (0 : Fin m → ℝ) ∈ interior (f.coord '' (P + {-p})) := by
    have h := (memRelInt_iff_of_frame hP'.2.2 f).mp (memRelInt_add_singleton hP.2.2 hp)
    rwa [map_zero] at h
  obtain ⟨w, hw0, hwdim⟩ := exists_facet_of_mem_interior hm (hP'.1.image f.coord) h0'
  have hww : 0 < w ⬝ᵥ w := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw0
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (w i))
      ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
  set r := Real.sqrt (w ⬝ᵥ w) with hr_def
  have hr : 0 < r := Real.sqrt_pos.mpr hww
  set u : Fin n → ℝ := f.embed (r⁻¹ • w) with hu_def
  have huW : u ∈ W := f.embed_mem _
  have hu1 : u ⬝ᵥ u = 1 := by
    rw [hu_def, f.dot_embed, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hsq : r ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hww.le
    field_simp [hr.ne']
    exact hsq.symm
  have hcu : f.coord u = r⁻¹ • w := f.coord_embed _
  have hdim : Module.finrank ℝ (vectorSpan ℝ (normalFace (P + {-p}) u)) = m - 1 := by
    rw [← f.finrank_vectorSpan_coord (le_trans (vectorSpan_subset (normalFace_subset _ u)) hP'.2.1.le),
      ← f.normalFace_coord huW, hcu, normalFace_smul _ w (inv_pos.mpr hr)]
    exact hwdim
  rw [← facetNormals_add_singleton hP hm (-p)]
  exact ⟨u, (mem_facetNormals hP' hm).mpr ⟨huW, hu1, hdim⟩⟩

/-- **Pyramid volume decomposition over facets**: for a polytope `P` in `W` with `0 ∈ relint_W(P)`
and `0 ∈ P` (hence `P ⊆ W`), the volume of `f.coord '' P` equals the sum of the volumes of the
pyramids over its facets `u ∈ facetNormals W m P`, and `P` is covered by those pyramids. -/
theorem volume_eq_sum_facets_pyramid_and_cover {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 1 ≤ m)
    (h0P : (0 : Fin n → ℝ) ∈ P) (h0int : MemRelInt W hP.2.2 P 0)
    (f : OrthonormalFrame (m := m) W) :
    volume (f.coord '' P) =
        ∑ u ∈ facetNormals W m P, volume (pyramid (f.coord '' normalFace P u)) ∧
      f.coord '' P = ⋃ u ∈ facetNormals W m P, pyramid (f.coord '' normalFace P u) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set K : Set (Fin m → ℝ) := f.coord '' P with hK_def
  have hKpoly : IsPolytope K := hP.1.image f.coord
  obtain ⟨hKne, hKcpt, hKcvx⟩ := hKpoly.isConvexBody
  have hK0 : (0 : Fin m → ℝ) ∈ interior K := by
    have := (memRelInt_iff_of_frame hP.2.2 f).mp h0int
    rwa [map_zero] at this
  -- every nonzero direction `w : Fin m → ℝ` gives a proper face of `K`
  have hface_ne : ∀ w : Fin m → ℝ, w ≠ 0 → normalFace K w ≠ K := by
    intro w hw h
    have hf : (0 : Fin m → ℝ) ∈ normalFace K w := by rw [h]; exact interior_subset hK0
    have hpos := dotProduct_pos_of_mem_normalFace hK0 hw hf
    rw [dotProduct_zero] at hpos
    exact (lt_irrefl _ hpos).elim
  -- one representative direction per proper face of `K`, preferring `f.coord u` for facets!
  set S : Set (Set (Fin m → ℝ)) := {F | F ∈ range (normalFace K) ∧ F ≠ K}
  have hSfin : S.Finite := (finite_range_normalFace hKpoly).subset fun F hF => hF.1
  have hF_of_u : ∀ u ∈ facetNormals W m P,
      normalFace K (f.coord u) = f.coord '' normalFace P u := fun u hu =>
    f.normalFace_coord ((mem_facetNormals hP hm).mp hu).1 P
  -- map `u ∈ facetNormals W m P` to `f.coord u`
  set Ufac : Finset (Fin m → ℝ) := (facetNormals W m P).image f.coord with hUfac_def
  have hUfac_inj : Set.InjOn (normalFace K) Ufac := by
    intro w₁ hw₁ w₂ hw₂ heq
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw₁)
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw₂)
    have h1 := (mem_facetNormals hP hm).mp hu₁
    have h2 := (mem_facetNormals hP hm).mp hu₂
    rw [hF_of_u u₁ hu₁, hF_of_u u₂ hu₂] at heq
    have hPsubW : P ⊆ (W : Set (Fin n → ℝ)) := fun x hx => by
      have : x -ᵥ (0 : Fin n → ℝ) ∈ vectorSpan ℝ P := vsub_mem_vectorSpan ℝ hx h0P
      rw [vsub_eq_sub, sub_zero, hP.2.1] at this
      exact this
    have hface_eq : normalFace P u₁ = normalFace P u₂ := by
      ext x
      constructor
      · intro hx
        have hmem : f.coord x ∈ f.coord '' normalFace P u₂ := heq ▸ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyx⟩ := hmem
        have hxy : x = y := f.coord_injOn (hPsubW hx.1) (hPsubW hy.1) hyx.symm
        rwa [hxy]
      · intro hx
        have hmem : f.coord x ∈ f.coord '' normalFace P u₁ := heq.symm ▸ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyx⟩ := hmem
        have hxy : x = y := f.coord_injOn (hPsubW hx.1) (hPsubW hy.1) hyx.symm
        rwa [hxy]
    rw [eq_of_normalFace_eq_facet hP hm h1.1 h2.1 h1.2.1 h2.2.1 h1.2.2 hface_eq]
  -- for every non-facet proper face `F ∈ S`, pick one representative direction
  set Snon : Finset (Set (Fin m → ℝ)) :=
    hSfin.toFinset.filter fun F => Module.finrank ℝ (vectorSpan ℝ F) ≠ m - 1
  have hex : ∀ F : Set (Fin m → ℝ), ∃ w : Fin m → ℝ,
      F ∈ Snon → w ≠ 0 ∧ normalFace K w = F := fun F => by
    by_cases hF : F ∈ Snon
    · have hFS : F ∈ S := hSfin.mem_toFinset.mp (Finset.mem_filter.mp hF).1
      obtain ⟨⟨w, rfl⟩, hFK⟩ := hFS
      exact ⟨w, fun _ => ⟨fun hw0 => hFK (hw0 ▸ normalFace_zero K), rfl⟩⟩
    · exact ⟨0, fun h => absurd h hF⟩
  choose g hg using hex
  set Unon : Finset (Fin m → ℝ) := Snon.image g with hUnon_def
  set U : Finset (Fin m → ℝ) := Ufac ∪ Unon with hU_def
  have hdisj : Disjoint Ufac Unon := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨F, hF, hgF⟩ := Finset.mem_image.mp hw2
    have hFne : Module.finrank ℝ (vectorSpan ℝ F) ≠ m - 1 := (Finset.mem_filter.mp hF).2
    have hFeq : normalFace K (f.coord u) = F := hgF ▸ (hg F hF).2
    have hdim : Module.finrank ℝ (vectorSpan ℝ (normalFace K (f.coord u))) = m - 1 := by
      rw [hF_of_u u hu,
        f.finrank_vectorSpan_coord (le_trans (vectorSpan_subset (normalFace_subset P u)) hP.2.1.le)]
      exact ((mem_facetNormals hP hm).mp hu).2.2
    exact hFne (hFeq ▸ hdim)
  have hU0 : ∀ w ∈ U, w ≠ 0 := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw1 | hw2
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw1
      have h1 := (mem_facetNormals hP hm).mp hu
      exact fun h0 => facetNormals_ne_zero hP hm hu ((f.coord_eq_zero_iff h1.1).mp h0)
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hw2
      exact (hg F hF).1
  have hcov : ∀ v : Fin m → ℝ, v ≠ 0 → ∃ w ∈ U, normalFace K v = normalFace K w := by
    intro v hv
    by_cases hdim : Module.finrank ℝ (vectorSpan ℝ (normalFace K v)) = m - 1
    · -- facet: normalize `f.embed v`
      have hvv : 0 < v ⬝ᵥ v := by
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
        exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i))
          ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
      set r := Real.sqrt (v ⬝ᵥ v) with hr_def
      have hr : 0 < r := Real.sqrt_pos.mpr hvv
      set u : Fin n → ℝ := f.embed (r⁻¹ • v) with hu_def
      have huW : u ∈ W := f.embed_mem _
      have hu1 : u ⬝ᵥ u = 1 := by
        rw [hu_def, f.dot_embed, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        have hsq : r ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hvv.le
        field_simp [hr.ne']
        exact hsq.symm
      have hcu : f.coord u = r⁻¹ • v := f.coord_embed _
      have hFeq : normalFace K (f.coord u) = normalFace K v := by
        rw [hcu, normalFace_smul K v (inv_pos.mpr hr)]
      have hudim : Module.finrank ℝ (vectorSpan ℝ (normalFace P u)) = m - 1 := by
        rw [← f.finrank_vectorSpan_coord (le_trans (vectorSpan_subset (normalFace_subset P u)) hP.2.1.le),
          ← f.normalFace_coord huW, ← hK_def, hFeq]
        exact hdim
      have hu : u ∈ facetNormals W m P := (mem_facetNormals hP hm).mpr ⟨huW, hu1, hudim⟩
      exact ⟨f.coord u, Finset.mem_union_left _ (Finset.mem_image_of_mem f.coord hu), hFeq.symm⟩
    · have hFS : normalFace K v ∈ S := ⟨⟨v, rfl⟩, hface_ne v hv⟩
      have hFnon : normalFace K v ∈ Snon :=
        Finset.mem_filter.mpr ⟨hSfin.mem_toFinset.mpr hFS, hdim⟩
      exact ⟨g (normalFace K v), Finset.mem_union_right _ (Finset.mem_image_of_mem g hFnon),
        (hg _ hFnon).2.symm⟩
  have hinj : Set.InjOn (normalFace K) U := by
    intro w₁ hw₁ w₂ hw₂ heq
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hw₁) with h1 | h1 <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hw₂) with h2 | h2
    · exact hUfac_inj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) heq
    · exfalso
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp h2
      have hdim : Module.finrank ℝ (vectorSpan ℝ (normalFace K (f.coord u))) = m - 1 := by
        rw [hF_of_u u hu,
          f.finrank_vectorSpan_coord (le_trans (vectorSpan_subset (normalFace_subset P u)) hP.2.1.le)]
        exact ((mem_facetNormals hP hm).mp hu).2.2
      rw [heq, (hg F hF).2] at hdim
      exact (Finset.mem_filter.mp hF).2 hdim
    · exfalso
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
      have hdim : Module.finrank ℝ (vectorSpan ℝ (normalFace K (f.coord u))) = m - 1 := by
        rw [hF_of_u u hu,
          f.finrank_vectorSpan_coord (le_trans (vectorSpan_subset (normalFace_subset P u)) hP.2.1.le)]
        exact ((mem_facetNormals hP hm).mp hu).2.2
      rw [← heq, (hg F hF).2] at hdim
      exact (Finset.mem_filter.mp hF).2 hdim
    · obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨F₂, hF₂, rfl⟩ := Finset.mem_image.mp h2
      rw [(hg F₁ hF₁).2, (hg F₂ hF₂).2] at heq
      rw [heq]
  have hnon0 : ∀ w ∈ Unon, volume (pyramid (normalFace K w)) = 0 := by
    intro w hw
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hw
    have hle := finrank_vectorSpan_normalFace_le hKcvx hKcpt hKne (hg F hF).1
    have hne : Module.finrank ℝ (vectorSpan ℝ (normalFace K (g F))) ≠ m - 1 := by
      rw [(hg F hF).2]; exact (Finset.mem_filter.mp hF).2
    have hsp : Submodule.span ℝ (normalFace K (g F)) ≠ ⊤ := by
      intro htop
      have h1 := finrank_span_le_finrank_vectorSpan_add_one (ι := Fin m)
        (F := normalFace K (g F))
      rw [htop, finrank_top, finrank_fin_fun m] at h1
      omega
    exact measure_mono_null pyramid_subset_span (Measure.addHaar_submodule volume _ hsp)
  have hvol_eq : volume K = ∑ u ∈ facetNormals W m P, volume (pyramid (f.coord '' normalFace P u)) := by
    rw [volume_eq_sum_volume_pyramid hKcpt hKcvx hK0 U hU0 hcov hinj,
      hU_def, Finset.sum_union hdisj, Finset.sum_eq_zero hnon0, add_zero, hUfac_def]
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun u hu => by rw [hF_of_u u hu]
    · intro u₁ hu₁ u₂ hu₂ hceq
      exact f.coord_injOn ((mem_facetNormals hP hm).mp hu₁).1
        ((mem_facetNormals hP hm).mp hu₂).1 hceq
  refine ⟨hvol_eq, ?_⟩
  -- also prove `K = ⋃ u ∈ facetNormals W m P, pyramid (f.coord '' normalFace P u)`
  set K' : Set (Fin m → ℝ) := ⋃ u ∈ facetNormals W m P, pyramid (f.coord '' normalFace P u)
  have hsub : K' ⊆ K := iUnion₂_subset fun u hu => by
    rw [← hF_of_u u hu]
    exact pyramid_subset hKcvx (interior_subset hK0) (normalFace_subset K _)
  have hK'cpt : IsCompact K' :=
    (facetNormals W m P).finite_toSet.isCompact_biUnion fun u hu =>
      isCompact_pyramid (isCompact_normalFace hKcpt (f.coord u) |> fun h => (hF_of_u u hu) ▸ h)
  have hK'vol : volume K' = volume K := by
    have hle1 : volume K' ≤ volume K := measure_mono hsub
    have hle2 : volume K ≤ volume K' := by
      rw [hvol_eq]
      have hdisj_pyr : Set.PairwiseDisjoint (facetNormals W m P : Set (Fin n → ℝ))
          (fun u => pyramid (f.coord '' normalFace P u)) |> fun _ =>
          ∀ u ∈ facetNormals W m P, ∀ v ∈ facetNormals W m P, u ≠ v →
            AEDisjoint volume (pyramid (f.coord '' normalFace P u))
              (pyramid (f.coord '' normalFace P v)) := fun u hu v hv huv => by
        rw [← hF_of_u u hu, ← hF_of_u v hv]
        refine aedisjoint_pyramid_normalFace hKcpt hK0
          (fun h0 => facetNormals_ne_zero hP hm hu ((f.coord_eq_zero_iff ((mem_facetNormals hP hm).mp hu).1).mp h0))
          (fun h0 => facetNormals_ne_zero hP hm hv ((f.coord_eq_zero_iff ((mem_facetNormals hP hm).mp hv).1).mp h0))
          ?_
        intro hfeq
        have hc : f.coord u = f.coord v :=
          hUfac_inj (Finset.mem_coe.mpr (Finset.mem_image_of_mem f.coord hu))
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem f.coord hv)) hfeq
        exact huv (f.coord_injOn ((mem_facetNormals hP hm).mp hu).1
          ((mem_facetNormals hP hm).mp hv).1 hc)
      rw [measure_biUnion_finset₀ (fun u hu v hv huv =>
          hdisj_pyr u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) huv)
        (fun u hu => (isCompact_pyramid ((hF_of_u u hu) ▸
          isCompact_normalFace hKcpt (f.coord u))).measurableSet.nullMeasurableSet)]
    exact le_antisymm hle1 hle2
  have hint_sub : interior K ⊆ K' := by
    intro x hx
    by_contra hx'
    have hopen : IsOpen (interior K \ K') := isOpen_interior.sdiff hK'cpt.isClosed
    have hpos : 0 < volume (interior K \ K') := hopen.measure_pos volume ⟨x, hx, hx'⟩
    have hdisj' : Disjoint K' (interior K \ K') := disjoint_sdiff_self_right
    have hunion_sub : K' ∪ (interior K \ K') ⊆ K :=
      union_subset hsub (Set.sdiff_subset.trans interior_subset)
    have hadd : volume K' + volume (interior K \ K') ≤ volume K := by
      rw [← measure_union hdisj' hopen.measurableSet]
      exact measure_mono hunion_sub
    have hfin : volume K ≠ ⊤ := hKcpt.measure_lt_top.ne
    rw [hK'vol] at hadd
    have : volume (interior K \ K') = 0 := by
      have hadd' : volume K + volume (interior K \ K') ≤ volume K + 0 := by simpa using hadd
      have h1 := (ENNReal.add_le_add_iff_left hfin).mp hadd'
      exact nonpos_iff_eq_zero.mp h1
    exact hpos.ne' this
  have hKsub : K ⊆ K' := by
    calc K ⊆ closure K := subset_closure
      _ = closure (interior K) :=
          (hKcvx.closure_interior_eq_closure_of_nonempty_interior ⟨0, hK0⟩).symm
      _ ⊆ closure K' := closure_mono hint_sub
      _ = K' := hK'cpt.isClosed.closure_eq
  exact Set.Subset.antisymm hKsub hsub

/-- **[CP22, Lemma 6.7] for a centered polytope**: if `0 ∈ P` and `0 ∈ relint_W(P)`, then
`Vol_W(P) = (1 / m) ∑_{u ∈ facetNormals W m P} h_P(u) Vol_{W_u}(F(P, u))`. -/
theorem subspaceVolume_eq_sum_facets_of_zero {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 1 ≤ m)
    (h0P : (0 : Fin n → ℝ) ∈ P) (h0int : MemRelInt W hP.2.2 P 0) :
    subspaceVolume W P =
      (1 / (m : ℝ)) * ∑ u ∈ facetNormals W m P,
        support P u * subspaceVolume (facetSubspace W u) (normalFace P u) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  obtain ⟨f⟩ := exists_orthonormalFrame W hP.2.2
  have hvol := (volume_eq_sum_facets_pyramid_and_cover hP hm h0P h0int f).1
  rw [subspaceVolume_eq_of_frame f, hvol]
  have hfin : ∀ u ∈ facetNormals W (m' + 1) P,
      volume (pyramid (f.coord '' normalFace P u)) ≠ ⊤ := fun u hu => by
    have hcpt : IsCompact (pyramid (f.coord '' normalFace P u)) :=
      isCompact_pyramid ((isCompact_normalFace hP.1.isConvexBody.2.1 u).image
        f.coord.continuous_of_finiteDimensional)
    exact hcpt.measure_lt_top.ne
  rw [ENNReal.toReal_sum hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨huW, hu1, -⟩ := (mem_facetNormals hP hm).mp hu
  have hu0 : u ≠ 0 := facetNormals_ne_zero hP hm hu
  have hpyr_img : pyramid (f.coord '' normalFace P u) = f.coord '' pyramid (normalFace P u) := by
    ext y
    simp only [Set.mem_image, pyramid]
    constructor
    · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨t • x, ⟨t, ht, x, hx, rfl⟩, map_smul f.coord t x⟩
    · rintro ⟨_, ⟨t, ht, x, hx, rfl⟩, rfl⟩
      exact ⟨t, ht, f.coord x, ⟨x, hx, rfl⟩, (map_smul f.coord t x).symm⟩
  have h0K : (0 : Fin (m' + 1) → ℝ) ∈ interior (f.coord '' P) := by
    have := (memRelInt_iff_of_frame hP.2.2 f).mp h0int
    rwa [map_zero] at this
  have hcu0 : f.coord u ≠ 0 := fun h0 => hu0 ((f.coord_eq_zero_iff huW).mp h0)
  have hsupp_pos : 0 < support P u := by
    rw [← f.support_coord huW P]
    exact support_pos_of_mem_interior (hP.1.image f.coord).isConvexBody.2.1
      (hP.1.image f.coord).isConvexBody.1 h0K hcu0
  rw [hpyr_img, ← subspaceVolume_eq_of_frame f,
    subspaceVolume_pyramid_unit W hP.2.2 huW hu1 (isCompact_normalFace hP.1.isConvexBody.2.1 u)
      hsupp_pos (fun x hx => support_eq_of_mem_normalFace hx)]
  change support P u / ((m' : ℝ) + 1) * subspaceVolume (facetSubspace W u) (normalFace P u) = _
  push_cast
  ring

/-- **Minkowski's facet-area relation ([CP22, (6.6)])**:
`∑_{u ∈ facetNormals W m P} Vol_{W_u}(F(P, u)) • u = 0`.
Proved by translating a centered copy of `P` by tiny vectors `t • z` (`z ∈ W`) and equating
`subspaceVolume_eq_sum_facets_of_zero`. -/
theorem sum_subspaceVolume_facet_smul_eq_zero {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 1 ≤ m) :
    ∑ u ∈ facetNormals W m P, subspaceVolume (facetSubspace W u) (normalFace P u) • u = 0 := by
  -- reduce to a centered translate `Q = P + {-p}`
  obtain ⟨p, hpP, hpInt⟩ := exists_memRelInt hP
  set Q : Set (Fin n → ℝ) := P + {-p} with hQ_def
  have hQ : IsFullPolytopeIn W m Q := hP.add_singleton (-p)
  have h0Q : (0 : Fin n → ℝ) ∈ Q := ⟨p, hpP, -p, rfl, add_neg_cancel p⟩
  have h0Qint : MemRelInt W hQ.2.2 Q 0 := memRelInt_add_singleton hP.2.2 hpInt
  have hfacQ : facetNormals W m Q = facetNormals W m P := facetNormals_add_singleton hP hm (-p)
  have hvolF : ∀ u : Fin n → ℝ,
      subspaceVolume (facetSubspace W u) (normalFace Q u) =
        subspaceVolume (facetSubspace W u) (normalFace P u) := fun u => by
    rw [hQ_def, normalFace_add_singleton, subspaceVolume_add_singleton]
  set S : Fin n → ℝ :=
    ∑ u ∈ facetNormals W m P, subspaceVolume (facetSubspace W u) (normalFace P u) • u with hS_def
  have hSW : S ∈ W :=
    Submodule.sum_mem W fun u hu => Submodule.smul_mem W _ ((mem_facetNormals hP hm).mp hu).1
  have hSdot : ∀ z ∈ W, S ⬝ᵥ z = 0 := by
    intro z hzW
    obtain ⟨f⟩ := exists_orthonormalFrame W hQ.2.2
    have h0K : (0 : Fin m → ℝ) ∈ interior (f.coord '' Q) := by
      have := (memRelInt_iff_of_frame hQ.2.2 f).mp h0Qint
      rwa [map_zero] at this
    have hc : Continuous fun t : ℝ => -(t • f.coord z) := by fun_prop
    have hev : ∀ᶠ t in nhds (0 : ℝ), -(t • f.coord z) ∈ interior (f.coord '' Q) :=
      hc.continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds (by simpa using h0K))
    have hev' : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        -(t • f.coord z) ∈ interior (f.coord '' Q) ∧ t ∈ Set.Ioi 0 :=
      (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨t, htint, htpos⟩ := hev'.exists
    have htz_mem : -(t • z) ∈ Q := by
      obtain ⟨q, hqQ, hqf⟩ := interior_subset htint
      have hQsubW : Q ⊆ (W : Set (Fin n → ℝ)) := fun x hx => by
        have := vsub_mem_vectorSpan ℝ hx h0Q
        rw [vsub_eq_sub, sub_zero, hQ.2.1] at this
        exact this
      have htzW : -(t • z) ∈ W := neg_mem (Submodule.smul_mem W t hzW)
      have heq : q = -(t • z) := f.coord_injOn (hQsubW hqQ) htzW (by simpa [map_neg, map_smul] using hqf)
      exact heq ▸ hqQ
    have hQt : IsFullPolytopeIn W m (Q + {t • z}) := hQ.add_singleton (t • z)
    have h0Qt : (0 : Fin n → ℝ) ∈ Q + {t • z} :=
      ⟨-(t • z), htz_mem, t • z, rfl, neg_add_cancel _⟩
    have h0Qtint : MemRelInt W hQt.2.2 (Q + {t • z}) 0 := by
      have h1 : MemRelInt W hQ.2.2 Q (-(t • z)) :=
        (memRelInt_iff_of_frame hQ.2.2 f).mpr (by simpa [map_neg, map_smul] using htint)
      have h2 := memRelInt_add_singleton hQ.2.2 h1
      simpa [neg_neg] using h2
    have hv1 := subspaceVolume_eq_sum_facets_of_zero hQ hm h0Q h0Qint
    have hv2 := subspaceVolume_eq_sum_facets_of_zero hQt hm h0Qt h0Qtint
    rw [subspaceVolume_add_singleton] at hv2
    have hfacQt : facetNormals W m (Q + {t • z}) = facetNormals W m P := by
      rw [facetNormals_add_singleton hQ hm (t • z), hfacQ]
    rw [hfacQ] at hv1
    rw [hfacQt] at hv2
    have hdiff : (1 / (m : ℝ)) * ∑ u ∈ facetNormals W m P,
        (support (Q + {t • z}) u - support Q u) *
          subspaceVolume (facetSubspace W u) (normalFace P u) = 0 := by
      have heq1 : (∑ u ∈ facetNormals W m P,
          support (Q + {t • z}) u * subspaceVolume (facetSubspace W u) (normalFace (Q + {t • z}) u)) =
          ∑ u ∈ facetNormals W m P,
            support (Q + {t • z}) u * subspaceVolume (facetSubspace W u) (normalFace P u) :=
        Finset.sum_congr rfl fun u _ => by rw [normalFace_add_singleton, subspaceVolume_add_singleton, hvolF]
      have heq2 : (∑ u ∈ facetNormals W m P,
          support Q u * subspaceVolume (facetSubspace W u) (normalFace Q u)) =
          ∑ u ∈ facetNormals W m P,
            support Q u * subspaceVolume (facetSubspace W u) (normalFace P u) :=
        Finset.sum_congr rfl fun u _ => by rw [hvolF]
      rw [heq1] at hv2
      rw [heq2] at hv1
      have hsub : (1 / (m : ℝ)) * (∑ u ∈ facetNormals W m P,
            support (Q + {t • z}) u * subspaceVolume (facetSubspace W u) (normalFace P u)) -
          (1 / (m : ℝ)) * (∑ u ∈ facetNormals W m P,
            support Q u * subspaceVolume (facetSubspace W u) (normalFace P u)) = 0 := by
        linarith
      rw [← mul_sub, ← Finset.sum_sub_distrib] at hsub
      convert hsub using 2
      refine Finset.sum_congr rfl fun u _ => by ring
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hsum0 : ∑ u ∈ facetNormals W m P,
        (support (Q + {t • z}) u - support Q u) *
          subspaceVolume (facetSubspace W u) (normalFace P u) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (by positivity)
    have hsupp_diff : ∀ u, support (Q + {t • z}) u - support Q u = t * (u ⬝ᵥ z) := fun u => by
      rw [support_add_singleton hQ.1.isConvexBody.2.1 hQ.1.isConvexBody.1 (t • z) u,
        dotProduct_smul, smul_eq_mul]
      ring
    simp_rw [hsupp_diff] at hsum0
    have hSz : t * (S ⬝ᵥ z) = 0 := by
      rw [hS_def, sum_dotProduct, Finset.mul_sum]
      convert hsum0 using 2 with u _
      rw [smul_dotProduct, smul_eq_mul]
      ring
    exact (mul_eq_zero.mp hSz).resolve_left (mem_Ioi.mp htpos).ne'
  exact dotProduct_self_eq_zero.mp (hSdot S hSW)

/-- **[CP22, Lemma 6.7]**: for any `m`-dimensional polytope `P` in `W` (`m ≥ 1`),
`Vol_W(P) = (1 / m) ∑_{u ∈ facetNormals W m P} h_P(u) Vol_{W_u}(F(P, u))`, with no centering
assumption. -/
theorem subspaceVolume_eq_sum_facets {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 1 ≤ m) :
    subspaceVolume W P =
      (1 / (m : ℝ)) * ∑ u ∈ facetNormals W m P,
        support P u * subspaceVolume (facetSubspace W u) (normalFace P u) := by
  obtain ⟨p, hpP, hpInt⟩ := exists_memRelInt hP
  set Q : Set (Fin n → ℝ) := P + {-p} with hQ_def
  have hQ : IsFullPolytopeIn W m Q := hP.add_singleton (-p)
  have h0Q : (0 : Fin n → ℝ) ∈ Q := ⟨p, hpP, -p, rfl, add_neg_cancel p⟩
  have h0Qint : MemRelInt W hQ.2.2 Q 0 := memRelInt_add_singleton hP.2.2 hpInt
  have hvQ := subspaceVolume_eq_sum_facets_of_zero hQ hm h0Q h0Qint
  rw [hQ_def, subspaceVolume_add_singleton, facetNormals_add_singleton hP hm (-p)] at hvQ
  rw [hvQ]
  congr 1
  have hshift : ∀ u ∈ facetNormals W m P,
      support (P + {-p}) u * subspaceVolume (facetSubspace W u) (normalFace (P + {-p}) u) =
        support P u * subspaceVolume (facetSubspace W u) (normalFace P u) -
          (subspaceVolume (facetSubspace W u) (normalFace P u) • u) ⬝ᵥ p := fun u _ => by
    rw [support_add_singleton hP.1.isConvexBody.2.1 hP.1.isConvexBody.1 (-p) u,
      normalFace_add_singleton, subspaceVolume_add_singleton, dotProduct_neg, smul_dotProduct,
      smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hshift, Finset.sum_sub_distrib, ← sum_dotProduct,
    sum_subspaceVolume_facet_smul_eq_zero hP hm, zero_dotProduct, sub_zero]

/-- **Every relative boundary point of `P` lies in a facet**: if `x ∈ P` and `¬ MemRelInt W P x`,
then `x ∈ normalFace P u` for some `u ∈ facetNormals W m P`. -/
theorem exists_mem_facet_of_not_memRelInt {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 1 ≤ m)
    {x : Fin n → ℝ} (hxP : x ∈ P) (hxnot : ¬ MemRelInt W hP.2.2 P x) :
    ∃ u ∈ facetNormals W m P, x ∈ normalFace P u := by
  obtain ⟨p, hpP, hpInt⟩ := exists_memRelInt hP
  set Q : Set (Fin n → ℝ) := P + {-p} with hQ_def
  have hQ : IsFullPolytopeIn W m Q := hP.add_singleton (-p)
  have h0Q : (0 : Fin n → ℝ) ∈ Q := ⟨p, hpP, -p, rfl, add_neg_cancel p⟩
  have h0Qint : MemRelInt W hQ.2.2 Q 0 := memRelInt_add_singleton hP.2.2 hpInt
  obtain ⟨f⟩ := exists_orthonormalFrame W hQ.2.2
  have hcov := (volume_eq_sum_facets_pyramid_and_cover hQ hm h0Q h0Qint f).2
  set K : Set (Fin m → ℝ) := f.coord '' Q with hK_def
  have hKpoly : IsPolytope K := hQ.1.image f.coord
  obtain ⟨-, hKcpt, hKcvx⟩ := hKpoly.isConvexBody
  have hK0 : (0 : Fin m → ℝ) ∈ interior K := by
    have := (memRelInt_iff_of_frame hQ.2.2 f).mp h0Qint
    rwa [map_zero] at this
  set y : Fin n → ℝ := x + (-p) with hy_def
  have hyQ : y ∈ Q := ⟨x, hxP, -p, rfl, rfl⟩
  have hynot : f.coord y ∉ interior K := by
    intro hyint
    apply hxnot
    rw [memRelInt_iff_of_frame hP.2.2 f]
    have himg : f.coord '' Q = f.coord '' P + {-(f.coord p)} := by
      simpa [hQ_def, map_neg] using image_smul_add_smul f.coord 1 1 P {-p}
    have htr : f.coord '' P = (Homeomorph.addRight (f.coord p)) '' K := by
      rw [hK_def, himg]
      ext z
      simp only [Set.mem_image, Set.add_singleton, Homeomorph.coe_addRight]
      constructor
      · intro hz
        exact ⟨z + -(f.coord p), ⟨z, hz, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        simpa using hw
    rw [htr, ← (Homeomorph.addRight (f.coord p)).image_interior K]
    refine ⟨f.coord y, hyint, ?_⟩
    simp [hy_def, map_add, map_neg]
  have hyfr : f.coord y ∈ frontier K := ⟨subset_closure ⟨y, hyQ, rfl⟩, hynot⟩
  have hgy : gauge K (f.coord y) = 1 :=
    (gauge_eq_one_iff_mem_frontier hKcvx (mem_interior_iff_mem_nhds.mp hK0)).mpr hyfr
  have hycov : f.coord y ∈ ⋃ u ∈ facetNormals W m Q, pyramid (f.coord '' normalFace Q u) :=
    hcov ▸ ⟨y, hyQ, rfl⟩
  obtain ⟨u, hu, t, ht, z, hz, htz⟩ := Set.mem_iUnion₂.mp hycov
  obtain ⟨q, hqF, rfl⟩ := hz
  have htz' : t • f.coord q = f.coord y := htz
  have ht1 : t = 1 := by
    have hgz : gauge K (f.coord q) ≤ 1 := gauge_le_one_of_mem ⟨q, hqF.1, rfl⟩
    have hg1 : gauge K (t • f.coord q) = t * gauge K (f.coord q) :=
      gauge_smul_of_nonneg ht.1 (f.coord q)
    rw [htz', hgy] at hg1
    nlinarith [ht.1, ht.2, hgz, hg1, gauge_nonneg (s := K) (f.coord q)]
  subst ht1
  rw [one_smul] at htz'
  have hQsubW : Q ⊆ (W : Set (Fin n → ℝ)) := fun w hw => by
    have := vsub_mem_vectorSpan ℝ hw h0Q
    rw [vsub_eq_sub, sub_zero, hQ.2.1] at this
    exact this
  have hqy : q = y := f.coord_injOn (hQsubW hqF.1) (hQsubW hyQ) htz'
  have hyF : y ∈ normalFace Q u := hqy ▸ hqF
  rw [hQ_def, normalFace_add_singleton] at hyF
  obtain ⟨x', hx'F, _, rfl, hx'eq⟩ := hyF
  have hx'x : x' = x := by
    have : x' + -p = x + -p := hx'eq
    exact add_right_cancel this
  rw [facetNormals_add_singleton hP hm (-p)] at hu
  exact ⟨u, hu, hx'x ▸ hx'F⟩

/-- **Minkowski–Weyl H-representation of a polytope in `W`**: for an `m`-dimensional polytope `P`
in `W` (`m ≥ 1`), `p ∈ P`, and any `x` with `x - p ∈ W`,
`x ∈ P ↔ ∀ u ∈ facetNormals W m P, ⟨u, x⟩ ≤ h_P(u)`. -/
theorem mem_iff_forall_facetNormals {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 1 ≤ m)
    {p : Fin n → ℝ} (hpP : p ∈ P) {x : Fin n → ℝ} (hxW : x - p ∈ W) :
    x ∈ P ↔ ∀ u ∈ facetNormals W m P, u ⬝ᵥ x ≤ support P u := by
  constructor
  · intro hx u _
    exact le_support hP.1.isConvexBody.2.1 hx
  · intro hall
    by_contra hxnot
    obtain ⟨p₀, hp₀P, hp₀Int⟩ := exists_memRelInt hP
    set Q : Set (Fin n → ℝ) := P + {-p₀} with hQ_def
    have hQ : IsFullPolytopeIn W m Q := hP.add_singleton (-p₀)
    have h0Q : (0 : Fin n → ℝ) ∈ Q := ⟨p₀, hp₀P, -p₀, rfl, add_neg_cancel p₀⟩
    have h0Qint : MemRelInt W hQ.2.2 Q 0 := memRelInt_add_singleton hP.2.2 hp₀Int
    obtain ⟨f⟩ := exists_orthonormalFrame W hQ.2.2
    set K : Set (Fin m → ℝ) := f.coord '' Q with hK_def
    have hKpoly : IsPolytope K := hQ.1.image f.coord
    obtain ⟨-, hKcpt, hKcvx⟩ := hKpoly.isConvexBody
    have hK0 : (0 : Fin m → ℝ) ∈ interior K := by
      have := (memRelInt_iff_of_frame hQ.2.2 f).mp h0Qint
      rwa [map_zero] at this
    set y : Fin n → ℝ := x + (-p₀) with hy_def
    have hyW : y ∈ W := by
      have h1 : p - p₀ ∈ W := by
        have := vsub_mem_vectorSpan ℝ hpP hp₀P
        rwa [vsub_eq_sub, hP.2.1] at this
      have h2 : y = (x - p) + (p - p₀) := by rw [hy_def]; abel
      rw [h2]
      exact add_mem hxW h1
    have hynotQ : y ∉ Q := by
      rintro ⟨x', hx'P, _, rfl, hxeq⟩
      have : x' = x := add_right_cancel hxeq
      exact hxnot (this ▸ hx'P)
    have hQsubW : Q ⊆ (W : Set (Fin n → ℝ)) := fun w hw => by
      have := vsub_mem_vectorSpan ℝ hw h0Q
      rw [vsub_eq_sub, sub_zero, hQ.2.1] at this
      exact this
    have hynotK : f.coord y ∉ K := by
      rintro ⟨q, hqQ, hqf⟩
      exact hynotQ (f.coord_injOn (hQsubW hqQ) hyW hqf ▸ hqQ)
    set g := gauge K (f.coord y) with hg_def
    have hKnhds : K ∈ nhds (0 : Fin m → ℝ) := mem_interior_iff_mem_nhds.mp hK0
    have hgt1 : 1 < g := by
      by_contra hle
      push Not at hle
      have hmem : f.coord y ∈ K :=
        hKcpt.isClosed.closure_eq ▸
          mem_closure_of_gauge_le_one hKcvx (interior_subset hK0) (absorbent_nhds_zero hKnhds) hle
      exact hynotK hmem
    have hgpos : 0 < g := by linarith
    set z : Fin n → ℝ := g⁻¹ • y with hz_def
    have hzW : z ∈ W := Submodule.smul_mem W g⁻¹ hyW
    have hfz : f.coord z = g⁻¹ • f.coord y := map_smul f.coord g⁻¹ y
    have hgz : gauge K (f.coord z) = 1 := by
      rw [hfz, gauge_smul_of_nonneg (inv_nonneg.mpr hgpos.le), smul_eq_mul, ← hg_def,
        inv_mul_cancel₀ hgpos.ne']
    have hzfr : f.coord z ∈ frontier K :=
      (gauge_eq_one_iff_mem_frontier hKcvx hKnhds).mp hgz
    have hzK : f.coord z ∈ K := hKcpt.isClosed.frontier_subset hzfr
    obtain ⟨q, hqQ, hqf⟩ := hzK
    have hzQ : z ∈ Q := f.coord_injOn (hQsubW hqQ) hzW hqf ▸ hqQ
    have hznotInt : ¬ MemRelInt W hQ.2.2 Q z := fun hint =>
      hzfr.2 ((memRelInt_iff_of_frame hQ.2.2 f).mp hint)
    obtain ⟨u, huQ, hzF⟩ := exists_mem_facet_of_not_memRelInt hQ hm hzQ hznotInt
    have huP : u ∈ facetNormals W m P := (facetNormals_add_singleton hP hm (-p₀)) ▸ huQ
    obtain ⟨huW, -, -⟩ := (mem_facetNormals hP hm).mp huP
    have hu0 : u ≠ 0 := facetNormals_ne_zero hP hm huP
    have hcu0 : f.coord u ≠ 0 := fun h0 => hu0 ((f.coord_eq_zero_iff huW).mp h0)
    have hsuppQ_pos : 0 < support Q u := by
      rw [← f.support_coord huW Q]
      exact support_pos_of_mem_interior hKcpt hKpoly.isConvexBody.1 hK0 hcu0
    have huz : u ⬝ᵥ z = support Q u := support_eq_of_mem_normalFace hzF
    have huy : u ⬝ᵥ y = g * support Q u := by
      rw [← huz, hz_def, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hgpos.ne',
        one_mul]
    have hsuppQ : support Q u = support P u - u ⬝ᵥ p₀ := by
      rw [hQ_def, support_add_singleton hP.1.isConvexBody.2.1 hP.1.isConvexBody.1 (-p₀) u,
        dotProduct_neg]
      ring
    have hux : u ⬝ᵥ x ≤ support P u := hall u huP
    have huy_le : u ⬝ᵥ y ≤ support Q u := by
      rw [hy_def, dotProduct_add, dotProduct_neg, hsuppQ]
      linarith
    nlinarith

end FacetsAndHRep

end PosetSharedMiddle

