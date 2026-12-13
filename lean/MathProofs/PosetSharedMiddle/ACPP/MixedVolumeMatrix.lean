import MathProofs.PosetSharedMiddle.ACPP.SimplePolytope
import MathProofs.PosetSharedMiddle.ACPP.Hyperbolic
import MathProofs.PosetSharedMiddle.ACPP.MinkowskiQuadratic

/-!
# Mixed volume matrices, CP22 Theorem 6.15, and Alexandrov–Fenchel for simple polytopes

This file formalizes [CP22, §§6.3–6.5] in full generality on an `m`-dimensional subspace `W ≤ ℝⁿ`
(`m = k + 2 ≥ 2`):

* `mixedVolumeMatrix W k P₀ P`: the `d × d` mixed volume matrix `M` ([CP22, §6.3]) indexed by
  `FacetIdx W (k + 2) P₀ := {u // u ∈ facetNormals W (k + 2) P₀}`.
* **[CP22, Lemma 6.9]** (`mixedVolumeMatrix_mulVec_suppVec`, `bform_mixedVolumeMatrix_suppVec`):
  `(M *ᵥ h_A)_i = (k + 1)! V_{W_i}(F_A⟨i⟩, F_1⟨i⟩, …, F_k⟨i⟩)` and
  `⟨h_A, M h_B⟩ = (k + 2)! V_W(A, B, P_1, …, P_k)`.
* `ridgePullback`: the pullback linear transformation `T⟨i⟩` of [CP22, §6.4] mapping support
  vectors on `W` to support vectors on `facetSubspace W u` via [CP22, Lemma 6.6].
* **[CP22, Lemmas 6.10–6.14]**: `(6.11)`, `(Inh)`, irreducibility of `c • 1 + normalized M h`
  from `facetGraph_connected`, positivity of `h` and `M h`, and `(PullEq)`.
* **[CP22, Lemma 6.17]** (`isHyperbolic_mixedVolumeMatrix_two`): base case `m = 2` via
  `minkowskiQuadratic` and `isHyperbolic_of_complement`.
* **[CP22, Theorem 6.15]** (`isHyperbolic_mixedVolumeMatrix`): hyperbolicity of the mixed volume
  matrix for every `m = k + 2 ≥ 2`, proved by induction on `k` via
  `isHyperbolic_of_inh_pull_irreducible`.
* **Alexandrov–Fenchel for simple strongly isomorphic polytopes** (`alexandrovFenchel_simple`,
  `mixedVolume_mul_le_sq_of_simple`): for any simple polytope `K ⊂ ℝⁿ` with `0 ∈ interior K` and
  strongly isomorphic `L ⊂ ℝⁿ` with `0 ∈ interior L`,
  `mixedVolume K L (i - 1) * mixedVolume K L (i + 1) ≤ mixedVolume K L i ^ 2` for all `1 ≤ i ≤ n - 1`.

## Sources

[CP22] S. H. Chan, I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1, §§6.3–6.5
(Lemmas 6.9–6.14, Theorem 6.15, Lemma 6.17).
-/

namespace PosetSharedMiddle

open MeasureTheory Set Matrix
open scoped Pointwise Classical

/-! ### Definition and basic properties of the mixed volume matrix (CP22 §6.3) -/

section MatrixDef

/-- The finite index type of unit facet normals of an `m`-dimensional polytope `P₀` in `W`. -/
abbrev FacetIdx {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (m : ℕ) (P₀ : Set (Fin n → ℝ)) :=
  {u : Fin n → ℝ // u ∈ facetNormals W m P₀}

/-- The support vector `h_A` of a polytope `A` restricted to `FacetIdx W m P₀`. -/
noncomputable def suppVec {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (m : ℕ) (P₀ A : Set (Fin n → ℝ)) :
    FacetIdx W m P₀ → ℝ :=
  fun i => support A i.1

/-- The mixed volume matrix `M = M(W, A, P₁, …, P_k)` of [CP22, §6.3] for `m = k + 2 ≥ 2`. -/
noncomputable def mixedVolumeMatrix {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (k : ℕ)
    (P₀ : Set (Fin n → ℝ)) (P : Fin k → Set (Fin n → ℝ)) :
    Matrix (FacetIdx W (k + 2) P₀) (FacetIdx W (k + 2) P₀) ℝ :=
  Matrix.of fun i j =>
    if i = j then
      -((k.factorial : ℝ)) *
        ∑ v ∈ (facetNormals W (k + 2) P₀).filter (fun v => IsRidgePair W (k + 2) P₀ i.1 v),
          cotAngle i.1 v *
            subspaceMixedVolume (ridgeSubspace W i.1 v) k
              (fun t : Fin k => normalFace (P t) i.1 ∩ normalFace (P t) v)
    else if IsRidgePair W (k + 2) P₀ i.1 j.1 then
      (k.factorial : ℝ) * cscAngle i.1 j.1 *
        subspaceMixedVolume (ridgeSubspace W i.1 j.1) k
          (fun t : Fin k => normalFace (P t) i.1 ∩ normalFace (P t) j.1)
    else 0

/-- The mixed volume matrix is symmetric. -/
theorem mixedVolumeMatrix_transpose {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (k : ℕ)
    (P₀ : Set (Fin n → ℝ)) (P : Fin k → Set (Fin n → ℝ)) :
    (mixedVolumeMatrix W k P₀ P)ᵀ = mixedVolumeMatrix W k P₀ P := by
  ext i j
  simp only [Matrix.transpose_apply, mixedVolumeMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ite_false]
    by_cases hr : IsRidgePair W (k + 2) P₀ i.1 j.1
    · have hr' : IsRidgePair W (k + 2) P₀ j.1 i.1 := hr.symm
      simp only [hr, hr', ite_true]
      rw [cscAngle_comm j.1 i.1, ridgeSubspace_comm W j.1 i.1]
      have hinter : (fun t : Fin k => normalFace (P t) j.1 ∩ normalFace (P t) i.1) =
          fun t : Fin k => normalFace (P t) i.1 ∩ normalFace (P t) j.1 := by
        funext t; exact Set.inter_comm _ _
      rw [hinter]
    · have hr' : ¬IsRidgePair W (k + 2) P₀ j.1 i.1 := fun h => hr h.symm
      simp only [hr, hr', ite_false]

/-- Translation of the reference bodies `P t` leaves `mixedVolumeMatrix` unchanged. -/
theorem mixedVolumeMatrix_add_singleton {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (k : ℕ)
    (P₀ : Set (Fin n → ℝ)) (P : Fin k → Set (Fin n → ℝ)) (p : Fin k → Fin n → ℝ) :
    mixedVolumeMatrix W k P₀ (fun t => P t + {p t}) = mixedVolumeMatrix W k P₀ P := by
  have hinter : ∀ (u v : Fin n → ℝ) (t : Fin k),
      normalFace (P t + {p t}) u ∩ normalFace (P t + {p t}) v =
        (normalFace (P t) u ∩ normalFace (P t) v) + {p t} := by
    intro u v t
    ext y
    simp only [Set.mem_inter_iff, normalFace_add_singleton, Set.mem_add, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨x₁, hx₁, _, rfl, rfl⟩, ⟨x₂, hx₂, _, rfl, heq⟩⟩
      exact ⟨x₁, ⟨hx₁, add_right_cancel heq ▸ hx₂⟩, p t, rfl, rfl⟩
    · rintro ⟨x, ⟨hx₁, hx₂⟩, _, rfl, rfl⟩
      exact ⟨⟨x, hx₁, p t, rfl, rfl⟩, ⟨x, hx₂, p t, rfl, rfl⟩⟩
  have hmv : ∀ u v : Fin n → ℝ,
      subspaceMixedVolume (ridgeSubspace W u v) k
        (fun t : Fin k => normalFace (P t + {p t}) u ∩ normalFace (P t + {p t}) v) =
      subspaceMixedVolume (ridgeSubspace W u v) k
        (fun t : Fin k => normalFace (P t) u ∩ normalFace (P t) v) := fun u v => by
    have hfun : (fun t : Fin k => normalFace (P t + {p t}) u ∩ normalFace (P t + {p t}) v) =
        fun t : Fin k => (normalFace (P t) u ∩ normalFace (P t) v) + {p t} :=
      funext (hinter u v)
    rw [hfun, subspaceMixedVolume_add_singleton]
  ext i j
  simp only [mixedVolumeMatrix, Matrix.of_apply]
  split_ifs
  · congr 1
    exact Finset.sum_congr rfl fun v _ => by rw [hmv]
  · rw [hmv]
  · rfl

/-- For ridge pairs `(i, j)`, `M i j > 0` (by CP22 Lemma 6.3). -/
theorem mixedVolumeMatrix_pos_of_ridge {n k : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P₀ : Set (Fin n → ℝ)} (hP₀ : IsFullPolytopeIn W (k + 2) P₀)
    {P : Fin k → Set (Fin n → ℝ)} (hP : ∀ t, IsFullPolytopeIn W (k + 2) (P t))
    (hP_iso : ∀ t, StronglyIsomorphicIn W (P t) P₀)
    {i j : FacetIdx W (k + 2) P₀} (hr : IsRidgePair W (k + 2) P₀ i.1 j.1) :
    0 < mixedVolumeMatrix W k P₀ P i j := by
  have hij : i ≠ j := fun h => hr.ne hP₀ (by omega) (congrArg Subtype.val h.symm)
  simp only [mixedVolumeMatrix, Matrix.of_apply, hij, ite_false, hr, ite_true]
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hcsc : 0 < cscAngle i.1 j.1 := hr.cscAngle_pos hP₀ (by omega)
  have hR₀ := isFullPolytopeIn_ridge hP₀ (by omega) hr
  have hR_full : ∀ t : Fin k,
      IsFullPolytopeIn (ridgeSubspace W i.1 j.1) k (normalFace (P t) i.1 ∩ normalFace (P t) j.1) := by
    intro t
    have hrt : IsRidgePair W (k + 2) (P t) i.1 j.1 :=
      (isRidgePair_iff_of_stronglyIsomorphicIn hP₀ (hP t) (by omega) (hP_iso t).symm i.1 j.1).mp hr
    simpa using isFullPolytopeIn_ridge (hP t) (by omega) hrt
  have hR_iso : ∀ a b : Fin k,
      StronglyIsomorphicIn (ridgeSubspace W i.1 j.1)
        (normalFace (P a) i.1 ∩ normalFace (P a) j.1)
        (normalFace (P b) i.1 ∩ normalFace (P b) j.1) := fun a b =>
    ((hP_iso a).trans (hP_iso b).symm).ridge (hP a) (hP b) (by omega)
      ((isRidgePair_iff_of_stronglyIsomorphicIn hP₀ (hP a) (by omega) (hP_iso a).symm i.1 j.1).mp hr)
  have hRdim : Module.finrank ℝ (ridgeSubspace W i.1 j.1) = k := by simpa using hR₀.2.2
  have hmv := subspaceMixedVolume_pos_of_stronglyIsomorphicIn k hRdim _ hR_full hR_iso
  positivity

/-- Off-diagonal entries of `mixedVolumeMatrix` are nonnegative. -/
theorem mixedVolumeMatrix_nonneg_of_ne {n k : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P₀ : Set (Fin n → ℝ)} (hP₀ : IsFullPolytopeIn W (k + 2) P₀)
    {P : Fin k → Set (Fin n → ℝ)} (hP : ∀ t, IsFullPolytopeIn W (k + 2) (P t))
    (hP_iso : ∀ t, StronglyIsomorphicIn W (P t) P₀)
    {i j : FacetIdx W (k + 2) P₀} (hij : i ≠ j) :
    0 ≤ mixedVolumeMatrix W k P₀ P i j := by
  by_cases hr : IsRidgePair W (k + 2) P₀ i.1 j.1
  · exact (mixedVolumeMatrix_pos_of_ridge hP₀ hP hP_iso hr).le
  · simp [mixedVolumeMatrix, hij, hr]

end MatrixDef

/-! ### CP22 Lemma 6.9 -/

section Lemma69

/-- **[CP22, Lemma 6.9 (6.9)]**: for any full polytope `A` strongly isomorphic to `P₀` in `W`,
`(M *ᵥ h_A)_i = (k + 1)! · V_{W_i}(F(A, u_i), F(P₁, u_i), …, F(P_k, u_i))`. -/
theorem mixedVolumeMatrix_mulVec_suppVec {n k : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P₀ A : Set (Fin n → ℝ)} (hP₀ : IsFullPolytopeIn W (k + 2) P₀)
    (hA : IsFullPolytopeIn W (k + 2) A) (hA_iso : StronglyIsomorphicIn W A P₀)
    {P : Fin k → Set (Fin n → ℝ)} (hP : ∀ t, IsFullPolytopeIn W (k + 2) (P t))
    (hP_iso : ∀ t, StronglyIsomorphicIn W (P t) P₀) (i : FacetIdx W (k + 2) P₀) :
    (mixedVolumeMatrix W k P₀ P *ᵥ suppVec W (k + 2) P₀ A) i =
      ((k + 1).factorial : ℝ) *
        subspaceMixedVolume (facetSubspace W i.1) (k + 1)
          (Fin.cons (normalFace A i.1) (fun t : Fin k => normalFace (P t) i.1)) := by
  set F₀ := facetNormals W (k + 2) P₀
  set R_i := F₀.filter (fun v => IsRidgePair W (k + 2) P₀ i.1 v)
  -- Expand `(M *ᵥ h_A) i` into the diagonal term `j = i` plus the off-diagonal sum `j ≠ i`.
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : mixedVolumeMatrix W k P₀ P i i * suppVec W (k + 2) P₀ A i =
      ∑ v ∈ R_i, (k.factorial : ℝ) * (-(cotAngle i.1 v * support A i.1)) *
        subspaceMixedVolume (ridgeSubspace W i.1 v) k
          (fun t : Fin k => normalFace (P t) i.1 ∩ normalFace (P t) v) := by
    simp only [mixedVolumeMatrix, Matrix.of_apply, ite_true, suppVec]
    rw [neg_mul, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hoff : ∑ j ∈ Finset.univ.erase i,
      mixedVolumeMatrix W k P₀ P i j * suppVec W (k + 2) P₀ A j =
      ∑ v ∈ R_i, (k.factorial : ℝ) * (cscAngle i.1 v * support A v) *
        subspaceMixedVolume (ridgeSubspace W i.1 v) k
          (fun t : Fin k => normalFace (P t) i.1 ∩ normalFace (P t) v) := by
    have hfilt : ∑ j ∈ Finset.univ.erase i,
        mixedVolumeMatrix W k P₀ P i j * suppVec W (k + 2) P₀ A j =
        ∑ j ∈ (Finset.univ.erase i).filter (fun j : FacetIdx W (k + 2) P₀ =>
          IsRidgePair W (k + 2) P₀ i.1 j.1),
          (k.factorial : ℝ) * (cscAngle i.1 j.1 * support A j.1) *
            subspaceMixedVolume (ridgeSubspace W i.1 j.1) k
              (fun t : Fin k => normalFace (P t) i.1 ∩ normalFace (P t) j.1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
      simp only [mixedVolumeMatrix, Matrix.of_apply, hij, ite_false, suppVec]
      split_ifs with hr
      · ring
      · simp
    rw [hfilt]
    refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ heq
      exact Subtype.ext heq
    · intro v hv
      have hvF : v ∈ F₀ := (Finset.mem_filter.mp hv).1
      have hrv : IsRidgePair W (k + 2) P₀ i.1 v := (Finset.mem_filter.mp hv).2
      have hne : (⟨v, hvF⟩ : FacetIdx W (k + 2) P₀) ≠ i := fun h =>
        hrv.ne hP₀ (by omega) (congrArg Subtype.val h)
      exact ⟨⟨v, hvF⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hrv⟩,
        rfl⟩
    · intro _ _; rfl
  rw [hdiag, hoff, ← Finset.sum_add_distrib]
  -- Apply CP22 Lemma 6.6 + ridge–facet bijection + CP22 Lemma 6.8 on `facetSubspace W i.1`.
  have hiA : i.1 ∈ facetNormals W (k + 2) A :=
    facetNormals_eq_of_stronglyIsomorphicIn hA_iso.symm hP₀ hA (by omega) ▸ i.2
  have hiP : ∀ t, i.1 ∈ facetNormals W (k + 2) (P t) := fun t =>
    facetNormals_eq_of_stronglyIsomorphicIn (hP_iso t).symm hP₀ (hP t) (by omega) ▸ i.2
  let Q : Fin (k + 1) → Set (Fin n → ℝ) :=
    Fin.cons (normalFace A i.1) (fun t : Fin k => normalFace (P t) i.1)
  have hQ_full : ∀ s : Fin (k + 1), IsFullPolytopeIn (facetSubspace W i.1) (k + 1) (Q s) := by
    intro s
    refine Fin.cases ?_ (fun t => ?_) s
    · simpa [Q] using isFullPolytopeIn_facet hA (by omega) hiA
    · simpa [Q] using isFullPolytopeIn_facet (hP t) (by omega) (hiP t)
  have hQ_iso : ∀ s : Fin (k + 1),
      StronglyIsomorphicIn (facetSubspace W i.1) (Q s) (Q 0) := by
    intro s
    refine Fin.cases (StronglyIsomorphicIn.refl _ _) (fun t => ?_) s
    simpa [Q] using ((hP_iso t).trans hA_iso.symm).face (hP t) hA i.1
  have h68 := subspaceMixedVolume_eq_sum_facets k (W := facetSubspace W i.1) Q hQ_full hQ_iso
  simp only [Q, Fin.cons_zero, Fin.cons_succ] at h68
  have hFN_eq : facetNormals (facetSubspace W i.1) (k + 1) (normalFace A i.1) =
      R_i.image (ridgeNormal i.1) := by
    have h1 := facetNormals_eq_of_stronglyIsomorphicIn
      (hA_iso.symm.face hP₀ hA i.1) (isFullPolytopeIn_facet hP₀ (by omega) i.2)
      (isFullPolytopeIn_facet hA (by omega) hiA) (by omega)
    have h1' : facetNormals (facetSubspace W i.1) (k + 1) (normalFace P₀ i.1) =
        facetNormals (facetSubspace W i.1) (k + 1) (normalFace A i.1) := by simpa using h1
    rw [← h1']
    simpa using facetNormals_facet_eq_image_ridgeNormal hP₀ (by omega) i.2
  rw [h68, hFN_eq, Finset.sum_image (injOn_ridgeNormal hP₀ (by omega))]
  have hfact : ((k + 1).factorial : ℝ) * ((k + 1 : ℝ))⁻¹ = (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  rw [← mul_assoc, hfact, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hrv₀ : IsRidgePair W (k + 2) P₀ i.1 v := (Finset.mem_filter.mp hv).2
  have hrvA : IsRidgePair W (k + 2) A i.1 v :=
    (isRidgePair_iff_of_stronglyIsomorphicIn hP₀ hA (by omega) hA_iso.symm i.1 v).mp hrv₀
  have hrvP : ∀ t, IsRidgePair W (k + 2) (P t) i.1 v := fun t =>
    (isRidgePair_iff_of_stronglyIsomorphicIn hP₀ (hP t) (by omega) (hP_iso t).symm i.1 v).mp hrv₀
  have hi_info := (mem_facetNormals hP₀ (by omega)).mp hrv₀.1
  have hv_info := (mem_facetNormals hP₀ (by omega)).mp hrv₀.2.1
  have hsupp := support_normalFace_ridgeNormal hA (by omega) hrvA
  have hsub := facetSubspace_ridgeNormal (W := W) hi_info.2.1 hv_info.2.1
    (hrv₀.ne hP₀ (by omega)) (hrv₀.ne_neg hP₀ (by omega))
  have hfaces : (fun t : Fin k => normalFace (normalFace (P t) i.1) (ridgeNormal i.1 v)) =
      fun t : Fin k => normalFace (P t) i.1 ∩ normalFace (P t) v := funext fun t =>
    normalFace_ridgeNormal_eq_inter (hP t) (by omega) (hrvP t)
  rw [hsupp, hsub, hfaces]
  ring

/-- **[CP22, Lemma 6.9 (6.10)]**: for any full polytopes `A, B` strongly isomorphic to `P₀` in `W`,
`⟨h_A, M h_B⟩ = (k + 2)! · V_W(A, B, P₁, …, P_k)`. -/
theorem bform_mixedVolumeMatrix_suppVec {n k : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P₀ A B : Set (Fin n → ℝ)} (hP₀ : IsFullPolytopeIn W (k + 2) P₀)
    (hA : IsFullPolytopeIn W (k + 2) A) (hA_iso : StronglyIsomorphicIn W A P₀)
    (hB : IsFullPolytopeIn W (k + 2) B) (hB_iso : StronglyIsomorphicIn W B P₀)
    {P : Fin k → Set (Fin n → ℝ)} (hP : ∀ t, IsFullPolytopeIn W (k + 2) (P t))
    (hP_iso : ∀ t, StronglyIsomorphicIn W (P t) P₀) :
    bform (mixedVolumeMatrix W k P₀ P) (suppVec W (k + 2) P₀ A) (suppVec W (k + 2) P₀ B) =
      ((k + 2).factorial : ℝ) *
        subspaceMixedVolume W (k + 2) (Fin.cons A (Fin.cons B P)) := by
  rw [bform, dotProduct]
  have hterm : ∀ i : FacetIdx W (k + 2) P₀,
      suppVec W (k + 2) P₀ A i * (mixedVolumeMatrix W k P₀ P *ᵥ suppVec W (k + 2) P₀ B) i =
        ((k + 1).factorial : ℝ) * (support A i.1 *
          subspaceMixedVolume (facetSubspace W i.1) (k + 1)
            (Fin.cons (normalFace B i.1) (fun t : Fin k => normalFace (P t) i.1))) := by
    intro i
    rw [mixedVolumeMatrix_mulVec_suppVec hP₀ hB hB_iso hP hP_iso i]
    dsimp only [suppVec]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  let Q : Fin (k + 2) → Set (Fin n → ℝ) := Fin.cons A (Fin.cons B P)
  have hQ_full : ∀ s : Fin (k + 2), IsFullPolytopeIn W (k + 2) (Q s) := by
    intro s
    refine Fin.cases ?_ (fun r => Fin.cases ?_ (fun t => ?_) r) s
    · simpa [Q] using hA
    · simpa [Q] using hB
    · simpa [Q] using hP t
  have hQ_iso : ∀ s : Fin (k + 2), StronglyIsomorphicIn W (Q s) (Q 0) := by
    intro s
    refine Fin.cases (StronglyIsomorphicIn.refl _ _)
      (fun r => Fin.cases ?_ (fun t => ?_) r) s
    · simpa [Q] using hB_iso.trans hA_iso.symm
    · simpa [Q] using (hP_iso t).trans hA_iso.symm
  have h68 := subspaceMixedVolume_eq_sum_facets (k + 1) (W := W) Q hQ_full hQ_iso
  simp only [Q, Fin.cons_zero] at h68
  have hFN_A : facetNormals W (k + 2) A = facetNormals W (k + 2) P₀ :=
    facetNormals_eq_of_stronglyIsomorphicIn hA_iso hA hP₀ (by omega)
  rw [hFN_A] at h68
  have hsum_coe : ∑ i : FacetIdx W (k + 2) P₀,
      support A i.1 * subspaceMixedVolume (facetSubspace W i.1) (k + 1)
        (Fin.cons (normalFace B i.1) (fun t : Fin k => normalFace (P t) i.1)) =
      ∑ u ∈ facetNormals W (k + 2) P₀,
        support A u * subspaceMixedVolume (facetSubspace W u) (k + 1)
          (fun r : Fin (k + 1) => normalFace (Q r.succ) u) := by
    rw [← Finset.sum_coe_sort (facetNormals W (k + 2) P₀)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    funext r
    refine Fin.cases rfl (fun t => rfl) r
  rw [hsum_coe]
  have hfact : ((k + 2).factorial : ℝ) * (((k + 1 : ℕ) + 1 : ℝ))⁻¹ = ((k + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ (k + 1), Nat.cast_mul]
    have hne : ((k + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  rw [h68, ← mul_assoc, hfact]

end Lemma69

/-! ### Linearity density from CP22 Lemma 6.4 -/

section SupportDensity

/-- If two linear functionals on `FacetIdx W m P₀ → ℝ` agree on the support vectors of all simple
full polytopes strongly isomorphic to `P₀` in `W`, they are equal (from CP22 Lemma 6.4). -/
theorem linear_eq_of_eq_on_simple_support {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P₀ : Set (Fin n → ℝ)} (hP₀ : IsFullPolytopeIn W m P₀) (hm : 1 ≤ m)
    (hS : IsSimpleIn W m P₀)
    (φ ψ : (FacetIdx W m P₀ → ℝ) →ₗ[ℝ] ℝ)
    (heq : ∀ Q : Set (Fin n → ℝ), IsFullPolytopeIn W m Q → IsSimpleIn W m Q →
      StronglyIsomorphicIn W Q P₀ → φ (suppVec W m P₀ Q) = ψ (suppVec W m P₀ Q)) :
    φ = ψ := by
  obtain ⟨ε, hεpos, hpert⟩ := exists_stronglyIsomorphicIn_support_add hP₀ hm hS
  refine LinearMap.ext fun x => ?_
  set Sx : ℝ := ∑ i : FacetIdx W m P₀, |x i|
  have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set t : ℝ := ε / (2 * (Sx + 1)) with ht_def
  have htpos : 0 < t := div_pos hεpos (by positivity)
  let v : (Fin n → ℝ) → ℝ := fun u =>
    if hu : u ∈ facetNormals W m P₀ then t * x ⟨u, hu⟩ else 0
  have hv : ∀ u ∈ facetNormals W m P₀, |v u| < ε := by
    intro u hu
    dsimp only [v]
    simp only [hu, dite_true, abs_mul, abs_of_pos htpos]
    have hle : |x ⟨u, hu⟩| ≤ Sx :=
      Finset.single_le_sum (fun i _ => abs_nonneg (x i)) (Finset.mem_univ (⟨u, hu⟩ : FacetIdx W m P₀))
    have h1 : t * |x ⟨u, hu⟩| ≤ t * Sx := mul_le_mul_of_nonneg_left hle htpos.le
    have h2 : t * Sx < ε := by
      rw [ht_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨Q, hQfull, hQS, hQiso, hQsupp⟩ := hpert v hv
  have hQvec : suppVec W m P₀ Q = suppVec W m P₀ P₀ + t • x := by
    funext i
    simp only [suppVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hQsupp i.1 i.2]
    simp [v, i.2]
  have h1 := heq Q hQfull hQS hQiso
  have h0 := heq P₀ hP₀ hS (StronglyIsomorphicIn.refl W P₀)
  rw [hQvec, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h0] at h1
  exact mul_left_cancel₀ htpos.ne' (add_left_cancel h1)

/-- Bilinear version of `linear_eq_of_eq_on_simple_support`. -/
theorem bilinear_eq_of_eq_on_simple_support {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P₀ : Set (Fin n → ℝ)} (hP₀ : IsFullPolytopeIn W m P₀) (hm : 1 ≤ m)
    (hS : IsSimpleIn W m P₀)
    (F₁ F₂ : (FacetIdx W m P₀ → ℝ) →ₗ[ℝ] (FacetIdx W m P₀ → ℝ) →ₗ[ℝ] ℝ)
    (heq : ∀ A B : Set (Fin n → ℝ), IsFullPolytopeIn W m A → IsSimpleIn W m A →
      StronglyIsomorphicIn W A P₀ → IsFullPolytopeIn W m B → IsSimpleIn W m B →
      StronglyIsomorphicIn W B P₀ →
      F₁ (suppVec W m P₀ A) (suppVec W m P₀ B) = F₂ (suppVec W m P₀ A) (suppVec W m P₀ B)) :
    ∀ x y, F₁ x y = F₂ x y := by
  have hright : ∀ A : Set (Fin n → ℝ), IsFullPolytopeIn W m A → IsSimpleIn W m A →
      StronglyIsomorphicIn W A P₀ → ∀ y, F₁ (suppVec W m P₀ A) y = F₂ (suppVec W m P₀ A) y := by
    intro A hA hAS hAiso y
    have hlin := linear_eq_of_eq_on_simple_support hP₀ hm hS (F₁ (suppVec W m P₀ A))
      (F₂ (suppVec W m P₀ A)) (fun B hB hBS hBiso => heq A B hA hAS hAiso hB hBS hBiso)
    exact LinearMap.congr_fun hlin y
  intro x y
  have hlin := linear_eq_of_eq_on_simple_support hP₀ hm hS (F₁.flip y) (F₂.flip y)
    (fun A hA hAS hAiso => hright A hA hAS hAiso y)
  exact LinearMap.congr_fun hlin x

end SupportDensity

/-! ### Pullback operator and CP22 Lemmas 6.10–6.14 -/

section AtlasStep

/-- For a facet `i` of `P₀` (`m = k + 3`) and a facet `w` of `F(P₀, i.1)`, the unique ridge
neighbor `v` of `i` in `P₀` with `ridgeNormal i.1 v.1 = w.1`. -/
noncomputable def ridgeNeighbor {n k : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P₀ : Set (Fin n → ℝ)}
    (hP₀ : IsFullPolytopeIn W (k + 3) P₀) (i : FacetIdx W (k + 3) P₀)
    (w : FacetIdx (facetSubspace W i.1) (k + 2) (normalFace P₀ i.1)) :
    FacetIdx W (k + 3) P₀ :=
  ⟨(exists_ridge_of_mem_facetNormals_facet hP₀ (by omega) i.2
      (show w.1 ∈ facetNormals (facetSubspace W i.1) (k + 3 - 1) (normalFace P₀ i.1) from w.2)).choose,
    (exists_ridge_of_mem_facetNormals_facet hP₀ (by omega) i.2
      (show w.1 ∈ facetNormals (facetSubspace W i.1) (k + 3 - 1) (normalFace P₀ i.1) from w.2)).choose_spec.1.2.1⟩

theorem isRidgePair_ridgeNeighbor {n k : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P₀ : Set (Fin n → ℝ)}
    (hP₀ : IsFullPolytopeIn W (k + 3) P₀) (i : FacetIdx W (k + 3) P₀)
    (w : FacetIdx (facetSubspace W i.1) (k + 2) (normalFace P₀ i.1)) :
    IsRidgePair W (k + 3) P₀ i.1 (ridgeNeighbor hP₀ i w).1 :=
  (exists_ridge_of_mem_facetNormals_facet hP₀ (by omega) i.2
    (show w.1 ∈ facetNormals (facetSubspace W i.1) (k + 3 - 1) (normalFace P₀ i.1) from w.2)).choose_spec.1

theorem ridgeNormal_ridgeNeighbor {n k : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P₀ : Set (Fin n → ℝ)}
    (hP₀ : IsFullPolytopeIn W (k + 3) P₀) (i : FacetIdx W (k + 3) P₀)
    (w : FacetIdx (facetSubspace W i.1) (k + 2) (normalFace P₀ i.1)) :
    ridgeNormal i.1 (ridgeNeighbor hP₀ i w).1 = w.1 :=
  (exists_ridge_of_mem_facetNormals_facet hP₀ (by omega) i.2
    (show w.1 ∈ facetNormals (facetSubspace W i.1) (k + 3 - 1) (normalFace P₀ i.1) from w.2)).choose_spec.2

/-- The pullback matrix `T⟨i⟩` of [CP22, §6.4] mapping `ℝ^{F(P₀)}` to `ℝ^{F(F(P₀, i.1))}`:
`(T⟨i⟩ x)_w = csc θ⟨i, v(w)⟩ · x_{v(w)} − cot θ⟨i, v(w)⟩ · x_i`. -/
noncomputable def ridgePullback {n k : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P₀ : Set (Fin n → ℝ)}
    (hP₀ : IsFullPolytopeIn W (k + 3) P₀) (i : FacetIdx W (k + 3) P₀) :
    Matrix (FacetIdx (facetSubspace W i.1) (k + 2) (normalFace P₀ i.1))
      (FacetIdx W (k + 3) P₀) ℝ :=
  Matrix.of fun w j =>
    if j = ridgeNeighbor hP₀ i w then cscAngle i.1 (ridgeNeighbor hP₀ i w).1
    else if j = i then -cotAngle i.1 (ridgeNeighbor hP₀ i w).1
    else 0

theorem ridgePullback_mulVec_apply {n k : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P₀ : Set (Fin n → ℝ)}
    (hP₀ : IsFullPolytopeIn W (k + 3) P₀) (i : FacetIdx W (k + 3) P₀)
    (x : FacetIdx W (k + 3) P₀ → ℝ)
    (w : FacetIdx (facetSubspace W i.1) (k + 2) (normalFace P₀ i.1)) :
    (ridgePullback hP₀ i *ᵥ x) w =
      cscAngle i.1 (ridgeNeighbor hP₀ i w).1 * x (ridgeNeighbor hP₀ i w) -
        cotAngle i.1 (ridgeNeighbor hP₀ i w).1 * x i := by
  set v := ridgeNeighbor hP₀ i w
  have hvi : v ≠ i := fun h =>
    (isRidgePair_ridgeNeighbor hP₀ i w).ne hP₀ (by omega) (congrArg Subtype.val h)
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hvi.symm, Finset.mem_univ i⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase v).erase i, ridgePullback hP₀ i w j * x j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hjv : j ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp [ridgePullback, v, hjv, hji]
  rw [hrest, add_zero]
  simp only [ridgePullback, Matrix.of_apply, v, ite_true, hvi.symm, ite_false]
  ring

/-- `T⟨i⟩` sends the support vector of `A` to the support vector of its facet `F(A, i.1)`
(by CP22 Lemma 6.6). -/
theorem ridgePullback_mulVec_suppVec {n k : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P₀ A : Set (Fin n → ℝ)} (hP₀ : IsFullPolytopeIn W (k + 3) P₀)
    (hA : IsFullPolytopeIn W (k + 3) A) (hA_iso : StronglyIsomorphicIn W A P₀)
    (i : FacetIdx W (k + 3) P₀) :
    ridgePullback hP₀ i *ᵥ suppVec W (k + 3) P₀ A =
      suppVec (facetSubspace W i.1) (k + 2) (normalFace P₀ i.1) (normalFace A i.1) := by
  funext w
  rw [ridgePullback_mulVec_apply]
  have hrv₀ := isRidgePair_ridgeNeighbor hP₀ i w
  have hrvA : IsRidgePair W (k + 3) A i.1 (ridgeNeighbor hP₀ i w).1 :=
    (isRidgePair_iff_of_stronglyIsomorphicIn hP₀ hA (by omega) hA_iso.symm _ _).mp hrv₀
  have h66 := support_normalFace_ridgeNormal hA (by omega) hrvA
  rw [ridgeNormal_ridgeNeighbor hP₀ i w] at h66
  simpa [suppVec] using h66.symm

/-- **[CP22, Lemma 6.10 (6.11)]**: for any full polytopes `A, C` strongly isomorphic to `P₀` in
`W` (`m = k + 3`),
`⟨T⟨i⟩ h_A, M⟨i⟩ T⟨i⟩ h_C⟩ = (k + 2)! · V_{W_i}(F(A, u_i), F(C, u_i), F(P₁, u_i), …, F(P_k, u_i))`. -/
theorem bform_pullback_suppVec {n k : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P₀ A C : Set (Fin n → ℝ)} (hP₀ : IsFullPolytopeIn W (k + 3) P₀)
    (hA : IsFullPolytopeIn W (k + 3) A) (hA_iso : StronglyIsomorphicIn W A P₀)
    (hC : IsFullPolytopeIn W (k + 3) C) (hC_iso : StronglyIsomorphicIn W C P₀)
    {P : Fin (k + 1) → Set (Fin n → ℝ)} (hP : ∀ t, IsFullPolytopeIn W (k + 3) (P t))
    (hP_iso : ∀ t, StronglyIsomorphicIn W (P t) P₀) (i : FacetIdx W (k + 3) P₀) :
    let M_i := mixedVolumeMatrix (facetSubspace W i.1) k (normalFace P₀ i.1)
      (fun t : Fin k => normalFace (P t.succ) i.1)
    let B_i := (ridgePullback hP₀ i)ᵀ * M_i * ridgePullback hP₀ i
    bform B_i (suppVec W (k + 3) P₀ A) (suppVec W (k + 3) P₀ C) =
      ((k + 2).factorial : ℝ) *
        subspaceMixedVolume (facetSubspace W i.1) (k + 2)
          (Fin.cons (normalFace A i.1)
            (Fin.cons (normalFace C i.1) (fun t : Fin k => normalFace (P t.succ) i.1))) := by
  intro M_i B_i
  rw [bform_pullback, ridgePullback_mulVec_suppVec hP₀ hA hA_iso i,
    ridgePullback_mulVec_suppVec hP₀ hC hC_iso i]
  have hF₀ : IsFullPolytopeIn (facetSubspace W i.1) (k + 2) (normalFace P₀ i.1) := by
    simpa using isFullPolytopeIn_facet hP₀ (by omega) i.2
  have hiA : i.1 ∈ facetNormals W (k + 3) A :=
    facetNormals_eq_of_stronglyIsomorphicIn hA_iso.symm hP₀ hA (by omega) ▸ i.2
  have hiC : i.1 ∈ facetNormals W (k + 3) C :=
    facetNormals_eq_of_stronglyIsomorphicIn hC_iso.symm hP₀ hC (by omega) ▸ i.2
  have hiP : ∀ t, i.1 ∈ facetNormals W (k + 3) (P t) := fun t =>
    facetNormals_eq_of_stronglyIsomorphicIn (hP_iso t).symm hP₀ (hP t) (by omega) ▸ i.2
  exact bform_mixedVolumeMatrix_suppVec hF₀
    (by simpa using isFullPolytopeIn_facet hA (by omega) hiA) (hA_iso.face hA hP₀ i.1)
    (by simpa using isFullPolytopeIn_facet hC (by omega) hiC) (hC_iso.face hC hP₀ i.1)
    (fun t => by simpa using isFullPolytopeIn_facet (hP t.succ) (by omega) (hiP t.succ))
    (fun t => (hP_iso t.succ).face (hP t.succ) hP₀ i.1)

/-- **[CP22, Lemma 6.11 (`(Inh)`)]**: for every `x` and `i`,
`(M *ᵥ x)_i = ⟨x, B_i h⟩` where `h = h_{P 0}` and `B_i = T⟨i⟩ᵀ M⟨i⟩ T⟨i⟩`. -/
theorem mixedVolumeMatrix_inh {n k : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P₀ : Set (Fin n → ℝ)} (hP₀ : IsFullPolytopeIn W (k + 3) P₀)
    (hS : IsSimpleIn W (k + 3) P₀)
    {P : Fin (k + 1) → Set (Fin n → ℝ)} (hP : ∀ t, IsFullPolytopeIn W (k + 3) (P t))
    (hP_iso : ∀ t, StronglyIsomorphicIn W (P t) P₀) (i : FacetIdx W (k + 3) P₀)
    (x : FacetIdx W (k + 3) P₀ → ℝ) :
    let M := mixedVolumeMatrix W (k + 1) P₀ P
    let h := suppVec W (k + 3) P₀ (P 0)
    let M_i := mixedVolumeMatrix (facetSubspace W i.1) k (normalFace P₀ i.1)
      (fun t : Fin k => normalFace (P t.succ) i.1)
    let B_i := (ridgePullback hP₀ i)ᵀ * M_i * ridgePullback hP₀ i
    (M *ᵥ x) i = bform B_i x h := by
  intro M h M_i B_i
  let φ : (FacetIdx W (k + 3) P₀ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => (M *ᵥ v) i
      map_add' := fun v₁ v₂ => by simp [Matrix.mulVec_add]
      map_smul' := fun c v => by simp [Matrix.mulVec_smul] }
  let ψ : (FacetIdx W (k + 3) P₀ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => bform B_i v h
      map_add' := fun v₁ v₂ => bform_add_left B_i v₁ v₂ h
      map_smul' := fun c v => bform_smul_left B_i c v h }
  have hlin := linear_eq_of_eq_on_simple_support hP₀ (by omega) hS φ ψ fun A hA _ hA_iso => ?_
  · exact LinearMap.congr_fun hlin x
  · change (M *ᵥ suppVec W (k + 3) P₀ A) i = bform B_i (suppVec W (k + 3) P₀ A) h
    rw [mixedVolumeMatrix_mulVec_suppVec hP₀ hA hA_iso hP hP_iso i,
      bform_pullback_suppVec hP₀ hA hA_iso (hP 0) (hP_iso 0) hP hP_iso i]
    congr 2
    funext s
    refine Fin.cases rfl (fun r => Fin.cases rfl (fun t => rfl) r) s

/-- **[CP22, Lemma 6.14 (`(PullEq)`)]**: for every `x, y`,
`bform M x y = ∑ i, h i * bform (B i) x y`. -/
theorem mixedVolumeMatrix_pullEq {n k : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P₀ : Set (Fin n → ℝ)} (hP₀ : IsFullPolytopeIn W (k + 3) P₀)
    (hS : IsSimpleIn W (k + 3) P₀)
    {P : Fin (k + 1) → Set (Fin n → ℝ)} (hP : ∀ t, IsFullPolytopeIn W (k + 3) (P t))
    (hP_iso : ∀ t, StronglyIsomorphicIn W (P t) P₀)
    (x y : FacetIdx W (k + 3) P₀ → ℝ) :
    let M := mixedVolumeMatrix W (k + 1) P₀ P
    let h := suppVec W (k + 3) P₀ (P 0)
    let B : FacetIdx W (k + 3) P₀ → Matrix (FacetIdx W (k + 3) P₀) (FacetIdx W (k + 3) P₀) ℝ :=
      fun i => (ridgePullback hP₀ i)ᵀ *
        mixedVolumeMatrix (facetSubspace W i.1) k (normalFace P₀ i.1)
          (fun t : Fin k => normalFace (P t.succ) i.1) * ridgePullback hP₀ i
    bform M x y = ∑ i : FacetIdx W (k + 3) P₀, h i * bform (B i) x y := by
  intro M h B
  let F₁ : (FacetIdx W (k + 3) P₀ → ℝ) →ₗ[ℝ] (FacetIdx W (k + 3) P₀ → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => bform M u v)
      (fun u₁ u₂ v => bform_add_left M u₁ u₂ v) (fun c u v => bform_smul_left M c u v)
      (fun u v₁ v₂ => bform_add_right M u v₁ v₂) (fun c u v => bform_smul_right M c u v)
  let F₂ : (FacetIdx W (k + 3) P₀ → ℝ) →ₗ[ℝ] (FacetIdx W (k + 3) P₀ → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => ∑ i, h i * bform (B i) u v)
      (fun u₁ u₂ v => by simp [bform_add_left, mul_add, Finset.sum_add_distrib])
      (fun c u v => by
        simp only [bform_smul_left, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring)
      (fun u v₁ v₂ => by simp [bform_add_right, mul_add, Finset.sum_add_distrib])
      (fun c u v => by
        simp only [bform_smul_right, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring)
  refine bilinear_eq_of_eq_on_simple_support hP₀ (by omega) hS F₁ F₂ ?_ x y
  intro A C hA _ hA_iso hC _ hC_iso
  change bform M (suppVec W (k + 3) P₀ A) (suppVec W (k + 3) P₀ C) =
    ∑ i, h i * bform (B i) (suppVec W (k + 3) P₀ A) (suppVec W (k + 3) P₀ C)
  rw [bform_mixedVolumeMatrix_suppVec hP₀ hA hA_iso hC hC_iso hP hP_iso]
  have hterm : ∀ i : FacetIdx W (k + 3) P₀,
      h i * bform (B i) (suppVec W (k + 3) P₀ A) (suppVec W (k + 3) P₀ C) =
        ((k + 2).factorial : ℝ) * (support (P 0) i.1 *
          subspaceMixedVolume (facetSubspace W i.1) (k + 2)
            (Fin.cons (normalFace A i.1)
              (Fin.cons (normalFace C i.1) (fun t : Fin k => normalFace (P t.succ) i.1)))) := by
    intro i
    rw [bform_pullback_suppVec hP₀ hA hA_iso hC hC_iso hP hP_iso i]
    dsimp only [h, suppVec]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  -- Apply Lemma 6.8 to `Q := Fin.cons (P 0) (Fin.cons A (Fin.cons C (fun t => P t.succ)))`.
  let Q : Fin (k + 3) → Set (Fin n → ℝ) :=
    Fin.cons (P 0) (Fin.cons A (Fin.cons C (fun t : Fin k => P t.succ)))
  have hQ_full : ∀ s : Fin (k + 3), IsFullPolytopeIn W (k + 3) (Q s) := fun s => by
    refine Fin.cases ?_ (fun r => Fin.cases ?_ (fun q => Fin.cases ?_ (fun t => ?_) q) r) s
    · simpa [Q] using hP 0
    · simpa [Q] using hA
    · change IsFullPolytopeIn W (k + 3) C; exact hC
    · simpa [Q] using hP t.succ
  have hQ_iso : ∀ s : Fin (k + 3), StronglyIsomorphicIn W (Q s) (Q 0) := fun s => by
    refine Fin.cases (StronglyIsomorphicIn.refl _ _)
      (fun r => Fin.cases ?_ (fun q => Fin.cases ?_ (fun t => ?_) q) r) s
    · simpa [Q] using hA_iso.trans (hP_iso 0).symm
    · change StronglyIsomorphicIn W C (P 0); exact hC_iso.trans (hP_iso 0).symm
    · simpa [Q] using (hP_iso t.succ).trans (hP_iso 0).symm
  have h68 := subspaceMixedVolume_eq_sum_facets (k + 2) (W := W) Q hQ_full hQ_iso
  have hQ0 : Q 0 = P 0 := rfl
  have hFN_P0 : facetNormals W (k + 3) (P 0) = facetNormals W (k + 3) P₀ :=
    facetNormals_eq_of_stronglyIsomorphicIn (hP_iso 0) (hP 0) hP₀ (by omega)
  rw [hQ0, hFN_P0] at h68
  have hsum_coe : ∑ i : FacetIdx W (k + 3) P₀,
      support (P 0) i.1 * subspaceMixedVolume (facetSubspace W i.1) (k + 2)
        (Fin.cons (normalFace A i.1)
          (Fin.cons (normalFace C i.1) (fun t : Fin k => normalFace (P t.succ) i.1))) =
      ∑ u ∈ facetNormals W (k + 3) P₀,
        support (P 0) u * subspaceMixedVolume (facetSubspace W u) (k + 2)
          (fun r : Fin (k + 2) => normalFace (Q r.succ) u) := by
    rw [← Finset.sum_coe_sort (facetNormals W (k + 3) P₀)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    funext r
    refine Fin.cases rfl (fun q => Fin.cases rfl (fun t => rfl) q) r
  rw [hsum_coe]
  -- Permute `(P 0, A, C, P 1, …)` to `(A, C, P 0, P 1, …)` by the 3-cycle `(0 1 2)`.
  let e1 : Fin (k + 3) := ⟨1, by omega⟩
  let e2 : Fin (k + 3) := ⟨2, by omega⟩
  have h01 : (0 : Fin (k + 3)) ≠ e1 := fun h => by have := congrArg Fin.val h; simp [e1] at this
  have h02 : (0 : Fin (k + 3)) ≠ e2 := fun h => by have := congrArg Fin.val h; simp [e2] at this
  have h12 : e1 ≠ e2 := fun h => by have := congrArg Fin.val h; simp [e1, e2] at this
  let σ : Equiv.Perm (Fin (k + 3)) := Equiv.swap 0 e1 * Equiv.swap e1 e2
  have hQ_perm : Q ∘ σ = Fin.cons A (Fin.cons C P) := by
    funext s
    refine Fin.cases ?_ (fun r => Fin.cases ?_ (fun q => Fin.cases ?_ (fun t => ?_) q) r) s
    · have h0 : σ 0 = e1 := by
        show Equiv.swap 0 e1 (Equiv.swap e1 e2 0) = e1
        rw [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]
      change Q (σ 0) = A
      rw [h0]
      rfl
    · have h1 : σ (Fin.succ 0) = e2 := by
        have heq1 : (Fin.succ 0 : Fin (k + 3)) = e1 := by ext; simp [e1]
        rw [heq1]
        show Equiv.swap 0 e1 (Equiv.swap e1 e2 e1) = e2
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
      change Q (σ (Fin.succ 0)) = C
      rw [h1]
      rfl
    · have h2 : σ (Fin.succ (Fin.succ 0)) = 0 := by
        have heq2 : (Fin.succ (Fin.succ 0) : Fin (k + 3)) = e2 := by ext; simp [e2]
        rw [heq2]
        show Equiv.swap 0 e1 (Equiv.swap e1 e2 e2) = 0
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      change Q (σ (Fin.succ (Fin.succ 0))) = P 0
      rw [h2]
      rfl
    · have ht : σ t.succ.succ.succ = t.succ.succ.succ := by
        have hne0 : t.succ.succ.succ ≠ (0 : Fin (k + 3)) := Fin.succ_ne_zero _
        have hne1 : t.succ.succ.succ ≠ e1 := fun h => by
          have := congrArg Fin.val h; simp [e1] at this
        have hne2 : t.succ.succ.succ ≠ e2 := fun h => by
          have := congrArg Fin.val h; simp [e2] at this
        show Equiv.swap 0 e1 (Equiv.swap e1 e2 t.succ.succ.succ) = t.succ.succ.succ
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      change Q (σ t.succ.succ.succ) = P t.succ
      rw [ht]
      rfl
  have hmv_eq : subspaceMixedVolume W (k + 3) (Fin.cons A (Fin.cons C P)) =
      subspaceMixedVolume W (k + 3) Q := by
    rw [← hQ_perm, subspaceMixedVolume_comp_equiv]
  have hfact : ((k + 3).factorial : ℝ) * (((k + 2 : ℕ) + 1 : ℝ))⁻¹ = ((k + 2).factorial : ℝ) := by
    rw [Nat.factorial_succ (k + 2), Nat.cast_mul]
    have hne : ((k + 2 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  rw [hmv_eq, h68, ← mul_assoc, hfact]

/-- **[CP22, Lemma 6.13]**: when `0 ∈ relint_W(P 0)`, both `h = suppVec (P 0)` and `M *ᵥ h` are
strictly positive. -/
theorem mixedVolumeMatrix_pos_vec {n k : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P₀ : Set (Fin n → ℝ)} (hP₀ : IsFullPolytopeIn W (k + 3) P₀)
    {P : Fin (k + 1) → Set (Fin n → ℝ)} (hP : ∀ t, IsFullPolytopeIn W (k + 3) (P t))
    (hP_iso : ∀ t, StronglyIsomorphicIn W (P t) P₀)
    (h0 : MemRelInt W (hP 0).2.2 (P 0) 0) :
    (∀ i : FacetIdx W (k + 3) P₀, 0 < suppVec W (k + 3) P₀ (P 0) i) ∧
    (∀ i : FacetIdx W (k + 3) P₀,
      0 < (mixedVolumeMatrix W (k + 1) P₀ P *ᵥ suppVec W (k + 3) P₀ (P 0)) i) := by
  constructor
  · intro i
    have hi := (mem_facetNormals hP₀ (by omega)).mp i.2
    exact support_pos_of_memRelInt_zero (hP 0) h0 hi.1 (facetNormals_ne_zero hP₀ (by omega) i.2)
  · intro i
    rw [mixedVolumeMatrix_mulVec_suppVec hP₀ (hP 0) (hP_iso 0) hP hP_iso i]
    have hiP : ∀ t, i.1 ∈ facetNormals W (k + 3) (P t) := fun t =>
      facetNormals_eq_of_stronglyIsomorphicIn (hP_iso t).symm hP₀ (hP t) (by omega) ▸ i.2
    let Fseq : Fin (k + 2) → Set (Fin n → ℝ) :=
      Fin.cons (normalFace (P 0) i.1) (fun t : Fin (k + 1) => normalFace (P t) i.1)
    have hF_full : ∀ s : Fin (k + 2), IsFullPolytopeIn (facetSubspace W i.1) (k + 2) (Fseq s) :=
      fun s => Fin.cases (by simpa [Fseq] using isFullPolytopeIn_facet (hP 0) (by omega) (hiP 0))
        (fun t => by simpa [Fseq] using isFullPolytopeIn_facet (hP t) (by omega) (hiP t)) s
    have hF_iso : ∀ a b : Fin (k + 2),
        StronglyIsomorphicIn (facetSubspace W i.1) (Fseq a) (Fseq b) := by
      have hpa : ∀ s : Fin (k + 2),
          StronglyIsomorphicIn (facetSubspace W i.1) (Fseq s) (normalFace P₀ i.1) := fun s =>
        Fin.cases (by simpa [Fseq] using (hP_iso 0).face (hP 0) hP₀ i.1)
          (fun t => by simpa [Fseq] using (hP_iso t).face (hP t) hP₀ i.1) s
      exact fun a b => (hpa a).trans (hpa b).symm
    have hFdim : Module.finrank ℝ (facetSubspace W i.1) = k + 2 :=
      by simpa using (isFullPolytopeIn_facet hP₀ (by omega) i.2).2.2
    have hpos := subspaceMixedVolume_pos_of_stronglyIsomorphicIn (k + 2) hFdim Fseq hF_full hF_iso
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) hpos

/-- **[CP22, Lemma 6.12]**: for any strictly positive `h` with `M *ᵥ h > 0`, some positive
diagonal shift `c • 1 + normalized M h` is irreducible (from `facetGraph_connected` and
`mixedVolumeMatrix_pos_of_ridge`). -/
theorem mixedVolumeMatrix_irreducible {n k : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P₀ : Set (Fin n → ℝ)} (hP₀ : IsFullPolytopeIn W (k + 2) P₀)
    {P : Fin k → Set (Fin n → ℝ)} (hP : ∀ t, IsFullPolytopeIn W (k + 2) (P t))
    (hP_iso : ∀ t, StronglyIsomorphicIn W (P t) P₀)
    (h : FacetIdx W (k + 2) P₀ → ℝ) (hh : ∀ i, 0 < h i)
    (hMh : ∀ i, 0 < (mixedVolumeMatrix W k P₀ P *ᵥ h) i) :
    ∃ c : ℝ, (c • (1 : Matrix (FacetIdx W (k + 2) P₀) (FacetIdx W (k + 2) P₀) ℝ) +
      normalized (mixedVolumeMatrix W k P₀ P) h).IsIrreducible := by
  set M := mixedVolumeMatrix W k P₀ P
  set N := normalized M h
  set c : ℝ := 1 + ∑ i : FacetIdx W (k + 2) P₀, |N i i|
  set Q := c • (1 : Matrix (FacetIdx W (k + 2) P₀) (FacetIdx W (k + 2) P₀) ℝ) + N
  have hQ_diag : ∀ i, 0 < Q i i := by
    intro i
    simp only [Q, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hle : |N i i| ≤ ∑ j : FacetIdx W (k + 2) P₀, |N j j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (N j j)) (Finset.mem_univ i)
    linarith [neg_abs_le (N i i)]
  have hQ_nn : ∀ i j, 0 ≤ Q i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; exact (hQ_diag i).le
    · simp only [Q, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero,
        zero_add, N, normalized_apply]
      exact mul_nonneg (div_pos (hh i) (hMh i)).le
        (mixedVolumeMatrix_nonneg_of_ne hP₀ hP hP_iso hij)
  have hQ_ridge : ∀ {i j : FacetIdx W (k + 2) P₀},
      IsRidgePair W (k + 2) P₀ i.1 j.1 → 0 < Q i j := by
    intro i j hr
    have hij : i ≠ j := fun h => hr.ne hP₀ (by omega) (congrArg Subtype.val h.symm)
    simp only [Q, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero,
      zero_add, N, normalized_apply]
    exact mul_pos (div_pos (hh i) (hMh i)) (mixedVolumeMatrix_pos_of_ridge hP₀ hP hP_iso hr)
  refine ⟨c, (Matrix.isIrreducible_iff_exists_pow_pos hQ_nn).mpr fun i j => ?_⟩
  have hconn := facetGraph_connected hP₀ (by omega) i.2 j.2
  -- Induct along the ridge path from `i.1` to `j.1`.
  have hwalk : ∀ u : Fin n → ℝ, ∀ hu : u ∈ facetNormals W (k + 2) P₀,
      Relation.ReflTransGen (IsRidgePair W (k + 2) P₀) i.1 u →
      ∃ r : ℕ, 0 < r ∧ 0 < (Q ^ r) i ⟨u, hu⟩ := by
    intro u hu hpath
    induction hpath with
    | refl =>
        exact ⟨1, zero_lt_one, by simpa using hQ_diag i⟩
    | @tail a b _ hstep ih =>
        have ha : a ∈ facetNormals W (k + 2) P₀ := hstep.1
        obtain ⟨r, hrpos, hQr⟩ := ih ha
        refine ⟨r + 1, Nat.succ_pos r, ?_⟩
        rw [pow_succ, Matrix.mul_apply]
        have hprod : 0 < (Q ^ r) i ⟨a, ha⟩ * Q ⟨a, ha⟩ ⟨b, hu⟩ :=
          mul_pos hQr (hQ_ridge hstep)
        exact lt_of_lt_of_le hprod
          (Finset.single_le_sum
            (fun l _ => mul_nonneg (Matrix.pow_apply_nonneg hQ_nn r i l) (hQ_nn l ⟨b, hu⟩))
            (Finset.mem_univ (⟨a, ha⟩ : FacetIdx W (k + 2) P₀)))
  exact hwalk j.1 j.2 hconn

end AtlasStep

/-! ### CP22 Lemma 6.17 (base case `m = 2`), Theorem 6.15, and Alexandrov–Fenchel for simple polytopes -/

section Theorem615

/-- Two-dimensional Alexandrov–Fenchel inequality on any `2`-dimensional subspace `W ≤ ℝⁿ`
(derived from `minkowskiQuadratic`). -/
theorem alexandrovFenchel_dim_two {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {A B : Set (Fin n → ℝ)} (hA : IsFullPolytopeIn W 2 A) (hB : IsFullPolytopeIn W 2 B) :
    subspaceMixedVolume W 2 ![A, A] * subspaceMixedVolume W 2 ![B, B] ≤
      subspaceMixedVolume W 2 ![A, B] ^ 2 := by
  obtain ⟨f⟩ := exists_orthonormalFrame W hA.2.2
  set K : Set (Fin 2 → ℝ) := f.coord '' A
  set L : Set (Fin 2 → ℝ) := f.coord '' B
  have hK : IsPolytope K := hA.1.image f.coord
  have hL : IsPolytope L := hB.1.image f.coord
  have hKint : (interior K).Nonempty :=
    (f.interior_coord_nonempty_iff hA.1.isConvexBody.2.2 hA.1.isConvexBody.1 hA.2.1.le).mpr
      (by rw [hA.2.1, hA.2.2])
  have hmq := minkowskiQuadratic (n := 2) (by omega) hK.isConvexBody hL.isConvexBody hKint
    (mixedVolume K L) (fun a b ha hb => volume_smul_add_smul_eq_mixedVolume hK hL ha hb)
  have hV0 : subspaceMixedVolume W 2 ![A, A] = mixedVolume K L 0 := by
    rw [subspaceMixedVolume_eq_of_frame f, ← multiMixedVolume_eq_mixedVolume hK hL (by omega)]
    congr 1; funext t; fin_cases t <;> rfl
  have hV2 : subspaceMixedVolume W 2 ![B, B] = mixedVolume K L 2 := by
    rw [subspaceMixedVolume_eq_of_frame f, ← multiMixedVolume_eq_mixedVolume hK hL (by omega)]
    congr 1; funext t; fin_cases t <;> rfl
  have hV1 : subspaceMixedVolume W 2 ![A, B] = mixedVolume K L 1 := by
    rw [← subspaceMixedVolume_comp_equiv W ![A, B] (Equiv.swap 0 1),
      subspaceMixedVolume_eq_of_frame f, ← multiMixedVolume_eq_mixedVolume hK hL (by omega)]
    congr 1; funext t; fin_cases t <;> rfl
  rw [hV0, hV2, hV1]
  exact hmq

/-- **[CP22, Lemma 6.17]**: the mixed volume matrix of a `2`-dimensional polytope `P₀` in `W` is
hyperbolic. -/
theorem isHyperbolic_mixedVolumeMatrix_two {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P₀ : Set (Fin n → ℝ)} (hP₀ : IsFullPolytopeIn W 2 P₀)
    (P : Fin 0 → Set (Fin n → ℝ)) :
    IsHyperbolic (mixedVolumeMatrix W 0 P₀ P) := by
  set M := mixedVolumeMatrix W 0 P₀ P
  have hM : Mᵀ = M := mixedVolumeMatrix_transpose W 0 P₀ P
  apply isHyperbolic_of_complement hM
  set g := suppVec W 2 P₀ P₀
  refine ⟨g, fun v hv => ?_⟩
  -- Perturb `P₀` along `v` via CP22 Lemma 6.4 (every 2D polytope is simple).
  obtain ⟨ε, hεpos, hpert⟩ :=
    exists_stronglyIsomorphicIn_support_add hP₀ (by omega) (isSimpleIn_two hP₀)
  set Sv : ℝ := ∑ i : FacetIdx W 2 P₀, |v i|
  have hSv : 0 ≤ Sv := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set t : ℝ := ε / (2 * (Sv + 1)) with ht_def
  have htpos : 0 < t := div_pos hεpos (by positivity)
  let δ : (Fin n → ℝ) → ℝ := fun u =>
    if hu : u ∈ facetNormals W 2 P₀ then t * v ⟨u, hu⟩ else 0
  have hδ : ∀ u ∈ facetNormals W 2 P₀, |δ u| < ε := by
    intro u hu
    dsimp only [δ]
    simp only [hu, dite_true, abs_mul, abs_of_pos htpos]
    have hle : |v ⟨u, hu⟩| ≤ Sv :=
      Finset.single_le_sum (fun i _ => abs_nonneg (v i)) (Finset.mem_univ (⟨u, hu⟩ : FacetIdx W 2 P₀))
    have h1 : t * |v ⟨u, hu⟩| ≤ t * Sv := mul_le_mul_of_nonneg_left hle htpos.le
    have h2 : t * Sv < ε := by
      rw [ht_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨Q, hQfull, _, hQiso, hQsupp⟩ := hpert δ hδ
  have hQvec : suppVec W 2 P₀ Q = g + t • v := by
    funext i
    simp only [g, suppVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hQsupp i.1 i.2]
    simp [δ, i.2]
  -- Evaluate the three bilinear forms via CP22 Lemma 6.9 (6.10).
  have hgg : bform M g g = 2 * subspaceMixedVolume W 2 ![P₀, P₀] := by
    have h1 := bform_mixedVolumeMatrix_suppVec hP₀ hP₀ (StronglyIsomorphicIn.refl W P₀)
      hP₀ (StronglyIsomorphicIn.refl W P₀) (P := P) (fun s => Fin.elim0 s) (fun s => Fin.elim0 s)
    have hcons : Fin.cons P₀ (Fin.cons P₀ P) = ![P₀, P₀] := by
      funext s; fin_cases s <;> rfl
    rw [hcons] at h1
    simpa [M, g] using h1
  have hQQ : bform M (suppVec W 2 P₀ Q) (suppVec W 2 P₀ Q) =
      2 * subspaceMixedVolume W 2 ![Q, Q] := by
    have h1 := bform_mixedVolumeMatrix_suppVec hP₀ hQfull hQiso hQfull hQiso (P := P)
      (fun s => Fin.elim0 s) (fun s => Fin.elim0 s)
    have hcons : Fin.cons Q (Fin.cons Q P) = ![Q, Q] := by
      funext s; fin_cases s <;> rfl
    rw [hcons] at h1
    simpa [M] using h1
  have hQg : bform M (suppVec W 2 P₀ Q) g = 2 * subspaceMixedVolume W 2 ![Q, P₀] := by
    have h1 := bform_mixedVolumeMatrix_suppVec hP₀ hQfull hQiso hP₀
      (StronglyIsomorphicIn.refl W P₀) (P := P) (fun s => Fin.elim0 s) (fun s => Fin.elim0 s)
    have hcons : Fin.cons Q (Fin.cons P₀ P) = ![Q, P₀] := by
      funext s; fin_cases s <;> rfl
    rw [hcons] at h1
    simpa [M, g] using h1
  have haf : bform M (suppVec W 2 P₀ Q) (suppVec W 2 P₀ Q) * bform M g g ≤
      bform M (suppVec W 2 P₀ Q) g ^ 2 := by
    rw [hQQ, hgg, hQg]
    have h2d := alexandrovFenchel_dim_two hQfull hP₀
    nlinarith
  have hgv : bform M g v = 0 := by rw [bform_comm hM g v, hv]
  have hQg_eq : bform M (suppVec W 2 P₀ Q) g = bform M g g := by
    rw [hQvec, bform_add_left, bform_smul_left, hv, mul_zero, add_zero]
  have hQQ_eq : bform M (suppVec W 2 P₀ Q) (suppVec W 2 P₀ Q) =
      bform M g g + t ^ 2 * bform M v v := by
    rw [hQvec, bform_add_left, bform_add_right, bform_add_right, bform_smul_left,
      bform_smul_right, bform_smul_left, bform_smul_right, hv, hgv]
    ring
  have hgg_pos : 0 < bform M g g := by
    rw [hgg]
    have hvol : subspaceMixedVolume W 2 ![P₀, P₀] = subspaceVolume W P₀ := by
      have heq : (![P₀, P₀] : Fin 2 → Set (Fin n → ℝ)) = fun _ => P₀ := by
        funext s; fin_cases s <;> rfl
      rw [heq, subspaceMixedVolume_const W hP₀.2.2 hP₀.1]
    rw [hvol]
    exact mul_pos two_pos (subspaceVolume_pos_of_finrank W hP₀.2.2 hP₀.1 hP₀.2.1.le
      (by rw [hP₀.2.1, hP₀.2.2]))
  rw [hQQ_eq, hQg_eq] at haf
  have hprod : t ^ 2 * bform M v v * bform M g g ≤ 0 := by nlinarith
  have ht2g : 0 < t ^ 2 * bform M g g := mul_pos (sq_pos_of_pos htpos) hgg_pos
  have hprod' : (t ^ 2 * bform M g g) * bform M v v ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_right hprod' ht2g

/-- **[CP22, Theorem 6.15]**: for every `m = k + 2 ≥ 2`, every `m`-dimensional subspace `W ≤ ℝⁿ`,
every simple full `m`-polytope `P₀` in `W`, and any `k` full polytopes `P₁, …, P_k` strongly
isomorphic to `P₀`, the mixed volume matrix `mixedVolumeMatrix W k P₀ P` is hyperbolic. -/
theorem isHyperbolic_mixedVolumeMatrix :
    ∀ (k : ℕ) {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P₀ : Set (Fin n → ℝ)},
      IsFullPolytopeIn W (k + 2) P₀ → IsSimpleIn W (k + 2) P₀ →
      ∀ (P : Fin k → Set (Fin n → ℝ)),
        (∀ t, IsFullPolytopeIn W (k + 2) (P t)) →
        (∀ t, StronglyIsomorphicIn W (P t) P₀) →
        IsHyperbolic (mixedVolumeMatrix W k P₀ P) := by
  intro k
  induction k with
  | zero =>
      intro n W P₀ hP₀ _ P _ _
      exact isHyperbolic_mixedVolumeMatrix_two hP₀ P
  | succ k ih =>
      intro n W P₀ hP₀ hS P hP hP_iso
      -- Translate `P 0` so `0 ∈ relint_W(P 0)`; this leaves `M` unchanged!
      obtain ⟨p₀, -, hp₀int⟩ := exists_memRelInt (hP 0)
      let shift : Fin (k + 1) → Fin n → ℝ := fun t => if t = 0 then -p₀ else 0
      let P' : Fin (k + 1) → Set (Fin n → ℝ) := fun t => P t + {shift t}
      have hMeq : mixedVolumeMatrix W (k + 1) P₀ P' = mixedVolumeMatrix W (k + 1) P₀ P :=
        mixedVolumeMatrix_add_singleton W (k + 1) P₀ P shift
      rw [← hMeq]
      have hP' : ∀ t, IsFullPolytopeIn W (k + 3) (P' t) := fun t => (hP t).add_singleton (shift t)
      have hP'_iso : ∀ t, StronglyIsomorphicIn W (P' t) P₀ := fun t => by
        simpa [P'] using (hP_iso t).add_singleton (shift t) 0
      have h0int : MemRelInt W (hP' 0).2.2 (P' 0) 0 := by
        simpa [P', shift] using memRelInt_add_singleton (hP 0).2.2 hp₀int
      set M := mixedVolumeMatrix W (k + 1) P₀ P'
      set h := suppVec W (k + 3) P₀ (P' 0)
      let M_sub : FacetIdx W (k + 3) P₀ →
          (i : FacetIdx W (k + 3) P₀) →
          Matrix (FacetIdx (facetSubspace W i.1) (k + 2) (normalFace P₀ i.1))
            (FacetIdx (facetSubspace W i.1) (k + 2) (normalFace P₀ i.1)) ℝ :=
        fun _ i => mixedVolumeMatrix (facetSubspace W i.1) k (normalFace P₀ i.1)
          (fun t : Fin k => normalFace (P' t.succ) i.1)
      let B : FacetIdx W (k + 3) P₀ →
          Matrix (FacetIdx W (k + 3) P₀) (FacetIdx W (k + 3) P₀) ℝ :=
        fun i => (ridgePullback hP₀ i)ᵀ * M_sub i i * ridgePullback hP₀ i
      -- Hyperbolicity of each sink `B i` via the induction hypothesis + `IsHyperbolic.pullback`.
      have hypB : ∀ i : FacetIdx W (k + 3) P₀, IsHyperbolic (B i) := by
        intro i
        have hF₀ : IsFullPolytopeIn (facetSubspace W i.1) (k + 2) (normalFace P₀ i.1) := by
          simpa using isFullPolytopeIn_facet hP₀ (by omega) i.2
        have hFS : IsSimpleIn (facetSubspace W i.1) (k + 2) (normalFace P₀ i.1) := by
          simpa using hS.facet hP₀ (by omega) i.2
        have hiP' : ∀ t, i.1 ∈ facetNormals W (k + 3) (P' t) := fun t =>
          facetNormals_eq_of_stronglyIsomorphicIn (hP'_iso t).symm hP₀ (hP' t) (by omega) ▸ i.2
        have hMi := ih hF₀ hFS (fun t : Fin k => normalFace (P' t.succ) i.1)
          (fun t => by simpa using isFullPolytopeIn_facet (hP' t.succ) (by omega) (hiP' t.succ))
          (fun t => (hP'_iso t.succ).face (hP' t.succ) hP₀ i.1)
        exact hMi.pullback (ridgePullback hP₀ i)
      obtain ⟨hh, hMh⟩ := mixedVolumeMatrix_pos_vec hP₀ hP' hP'_iso h0int
      have hinh : ∀ (v : FacetIdx W (k + 3) P₀ → ℝ) (i : FacetIdx W (k + 3) P₀),
          (M *ᵥ v) i = bform (B i) v h := fun v i =>
        mixedVolumeMatrix_inh hP₀ hS hP' hP'_iso i v
      have hpull : ∀ v : FacetIdx W (k + 3) P₀ → ℝ,
          bform M v v ≤ ∑ i : FacetIdx W (k + 3) P₀, h i * bform (B i) v v := fun v =>
        le_of_eq (mixedVolumeMatrix_pullEq hP₀ hS hP' hP'_iso v v)
      have hirr := mixedVolumeMatrix_irreducible hP₀ hP' hP'_iso h hh hMh
      exact isHyperbolic_of_inh_pull_irreducible M (mixedVolumeMatrix_transpose W (k + 1) P₀ P')
        h hh hMh B hypB hinh hpull hirr

/-- **Alexandrov–Fenchel inequality for simple strongly isomorphic polytopes** ([CP22, (6.18)]):
for any `m = k + 2 ≥ 2`, simple full `m`-polytope `P₀` in `W`, and full polytopes
`A, B, P₁, …, P_k` all strongly isomorphic to `P₀` in `W`,
`V_W(A, A, P) · V_W(B, B, P) ≤ V_W(A, B, P)²`. -/
theorem alexandrovFenchel_simple {n k : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P₀ A B : Set (Fin n → ℝ)} (hP₀ : IsFullPolytopeIn W (k + 2) P₀)
    (hS : IsSimpleIn W (k + 2) P₀)
    (hA : IsFullPolytopeIn W (k + 2) A) (hA_iso : StronglyIsomorphicIn W A P₀)
    (hB : IsFullPolytopeIn W (k + 2) B) (hB_iso : StronglyIsomorphicIn W B P₀)
    (P : Fin k → Set (Fin n → ℝ))
    (hP : ∀ t, IsFullPolytopeIn W (k + 2) (P t))
    (hP_iso : ∀ t, StronglyIsomorphicIn W (P t) P₀) :
    subspaceMixedVolume W (k + 2) (Fin.cons A (Fin.cons A P)) *
        subspaceMixedVolume W (k + 2) (Fin.cons B (Fin.cons B P)) ≤
      subspaceMixedVolume W (k + 2) (Fin.cons A (Fin.cons B P)) ^ 2 := by
  have hyp := isHyperbolic_mixedVolumeMatrix k hP₀ hS P hP hP_iso
  set M := mixedVolumeMatrix W k P₀ P
  set v := suppVec W (k + 2) P₀ A
  set w := suppVec W (k + 2) P₀ B
  have hBB : bform M w w =
      ((k + 2).factorial : ℝ) * subspaceMixedVolume W (k + 2) (Fin.cons B (Fin.cons B P)) :=
    bform_mixedVolumeMatrix_suppVec hP₀ hB hB_iso hB hB_iso hP hP_iso
  have hAA : bform M v v =
      ((k + 2).factorial : ℝ) * subspaceMixedVolume W (k + 2) (Fin.cons A (Fin.cons A P)) :=
    bform_mixedVolumeMatrix_suppVec hP₀ hA hA_iso hA hA_iso hP hP_iso
  have hAB : bform M v w =
      ((k + 2).factorial : ℝ) * subspaceMixedVolume W (k + 2) (Fin.cons A (Fin.cons B P)) :=
    bform_mixedVolumeMatrix_suppVec hP₀ hA hA_iso hB hB_iso hP hP_iso
  have hBB_pos : 0 < bform M w w := by
    rw [hBB]
    let Q : Fin (k + 2) → Set (Fin n → ℝ) := Fin.cons B (Fin.cons B P)
    have hQ_full : ∀ s : Fin (k + 2), IsFullPolytopeIn W (k + 2) (Q s) :=
      fun s => Fin.cases (by simpa [Q] using hB)
        (fun r => Fin.cases (by simpa [Q] using hB) (fun t => by simpa [Q] using hP t) r) s
    have hQ_iso : ∀ a b : Fin (k + 2), StronglyIsomorphicIn W (Q a) (Q b) := by
      have h0 : ∀ s : Fin (k + 2), StronglyIsomorphicIn W (Q s) P₀ :=
        fun s => Fin.cases (by simpa [Q] using hB_iso)
          (fun r => Fin.cases (by simpa [Q] using hB_iso) (fun t => by simpa [Q] using hP_iso t) r) s
      exact fun a b => (h0 a).trans (h0 b).symm
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (subspaceMixedVolume_pos_of_stronglyIsomorphicIn (k + 2) hP₀.2.2 Q hQ_full hQ_iso)
  have hkey := hyp v w hBB_pos
  rw [hAA, hBB, hAB] at hkey
  have hfac2 : 0 < ((k + 2).factorial : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hkey' : ((k + 2).factorial : ℝ) ^ 2 *
      (subspaceMixedVolume W (k + 2) (Fin.cons A (Fin.cons A P)) *
        subspaceMixedVolume W (k + 2) (Fin.cons B (Fin.cons B P))) ≤
      ((k + 2).factorial : ℝ) ^ 2 *
        subspaceMixedVolume W (k + 2) (Fin.cons A (Fin.cons B P)) ^ 2 := by
    nlinarith
  exact le_of_mul_le_mul_left hkey' hfac2

/-- **Two-polytope Alexandrov–Fenchel inequality for simple strongly isomorphic polytopes**:
if `K, L ⊂ ℝⁿ` (`n ≥ 2`) are strongly isomorphic polytopes with `0 ∈ interior K`, `0 ∈ interior L`,
and `K` is simple, then `mixedVolume K L (i - 1) * mixedVolume K L (i + 1) ≤ mixedVolume K L i ^ 2`
for every `1 ≤ i ≤ n - 1`. -/
theorem mixedVolume_mul_le_sq_of_simple {n : ℕ} (hn : 2 ≤ n) {K L : Set (Fin n → ℝ)}
    (hK : IsPolytope K) (hL : IsPolytope L)
    (hK0 : (0 : Fin n → ℝ) ∈ interior K) (hL0 : (0 : Fin n → ℝ) ∈ interior L)
    (hS : IsSimpleIn (⊤ : Submodule ℝ (Fin n → ℝ)) n K)
    (hKL : StronglyIsomorphic K L) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ n) :
    mixedVolume K L (i - 1) * mixedVolume K L (i + 1) ≤ mixedVolume K L i ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hKfull : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin (k + 2) → ℝ)) (k + 2) K := by
    refine ⟨hK, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
    exact (interior_nonempty_iff_finrank_vectorSpan hK.isConvexBody.2.2 hK.isConvexBody.1).mp
      ⟨0, hK0⟩
  have hLfull : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin (k + 2) → ℝ)) (k + 2) L := by
    refine ⟨hL, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
    exact (interior_nonempty_iff_finrank_vectorSpan hL.isConvexBody.2.2 hL.isConvexBody.1).mp
      ⟨0, hL0⟩
  have hLiso : StronglyIsomorphicIn (⊤ : Submodule ℝ (Fin (k + 2) → ℝ)) L K :=
    stronglyIsomorphicIn_top_iff.mpr hKL.symm
  set j : ℕ := i - 1 with hj_def
  let P : Fin k → Set (Fin (k + 2) → ℝ) := fun t => if t.1 < j then L else K
  have hP_full : ∀ t : Fin k, IsFullPolytopeIn (⊤ : Submodule ℝ (Fin (k + 2) → ℝ)) (k + 2) (P t) :=
    fun t => by dsimp only [P]; split_ifs <;> assumption
  have hP_iso : ∀ t : Fin k,
      StronglyIsomorphicIn (⊤ : Submodule ℝ (Fin (k + 2) → ℝ)) (P t) K := fun t => by
    dsimp only [P]; split_ifs
    · exact hLiso
    · exact StronglyIsomorphicIn.refl _ _
  have haf := alexandrovFenchel_simple hKfull hS hKfull (StronglyIsomorphicIn.refl _ _)
    hLfull hLiso P hP_full hP_iso
  simp only [subspaceMixedVolume_top] at haf
  -- Align the three tuples with `fun t : Fin (k + 2) => if t.1 < r then L else K`.
  let LL : Fin (k + 2) → Set (Fin (k + 2) → ℝ) := Fin.cons L (Fin.cons L P)
  let KL : Fin (k + 2) → Set (Fin (k + 2) → ℝ) := Fin.cons K (Fin.cons L P)
  let KK : Fin (k + 2) → Set (Fin (k + 2) → ℝ) := Fin.cons K (Fin.cons K P)
  have hLL : multiMixedVolume LL = mixedVolume K L (i + 1) := by
    rw [← multiMixedVolume_eq_mixedVolume hK hL hi2]
    congr 1
    funext s
    refine Fin.cases ?_ (fun r => Fin.cases ?_ (fun t => ?_) r) s
    · simp [LL]
    · have h1 : (1 : ℕ) < i + 1 := by omega
      change L = if 1 < i + 1 then L else K
      simp [h1]
    · simp only [LL, Fin.cons_succ, P, Fin.val_succ]
      have hiff : t.1 < j ↔ t.1 + 1 + 1 < i + 1 := by omega
      simp [hiff]
  have hKL_eq : multiMixedVolume KL = mixedVolume K L i := by
    -- Move index `0` (`K`) to index `k + 1` (the end).
    let σ : Equiv.Perm (Fin (k + 2)) :=
      { toFun := fun t => if h : t.1 ≤ k then ⟨t.1 + 1, by omega⟩ else 0
        invFun := fun t => if h : 0 < t.1 then ⟨t.1 - 1, by omega⟩ else ⟨k + 1, by omega⟩
        left_inv := fun ⟨tv, htv⟩ => by
          ext; dsimp only
          by_cases h1 : tv ≤ k
          · simp only [h1, dite_true]
            have h2 : 0 < tv + 1 := by omega
            simp [h2]
          · simp only [h1, dite_false]
            have h2 : ¬(0 : ℕ) < (0 : Fin (k + 2)).1 := by simp
            simp only [h2, dite_false]
            omega
        right_inv := fun ⟨tv, htv⟩ => by
          ext; dsimp only
          by_cases h1 : 0 < tv
          · simp only [h1, dite_true]
            have h2 : tv - 1 ≤ k := by omega
            simp only [h2, dite_true]
            omega
          · simp only [h1, dite_false]
            have h2 : ¬k + 1 ≤ k := by omega
            simp only [h2, dite_false]
            simp only [Fin.val_zero]
            omega }
    rw [← multiMixedVolume_comp_equiv KL σ, ← multiMixedVolume_eq_mixedVolume hK hL (by omega)]
    congr 1
    funext ⟨tv, htv⟩
    change KL (σ ⟨tv, htv⟩) = if tv < i then L else K
    by_cases hlast : tv ≤ k
    · have hσ : σ ⟨tv, htv⟩ = ⟨tv + 1, by omega⟩ := by
        show (if h : tv ≤ k then (⟨tv + 1, by omega⟩ : Fin (k + 2)) else 0) = _
        simp only [hlast, dite_true]
      rw [hσ]
      cases tv with
      | zero =>
          have h0 : 0 < i := by omega
          change L = if 0 < i then L else K
          simp only [h0, ite_true]
      | succ s =>
          have hhs : (⟨s + 1 + 1, by omega⟩ : Fin (k + 2)) = (⟨s, by omega⟩ : Fin k).succ.succ := by
            ext; simp
          rw [hhs]
          simp only [KL, Fin.cons_succ, P]
          have hiff : s < j ↔ s + 1 < i := by omega
          simp [hiff]
    · have hσ : σ ⟨tv, htv⟩ = 0 := by
        show (if h : tv ≤ k then (⟨tv + 1, by omega⟩ : Fin (k + 2)) else 0) = 0
        simp only [hlast, dite_false]
      rw [hσ]
      have hnot : ¬tv < i := by omega
      simp [KL, hnot]
  have hKK : multiMixedVolume KK = mixedVolume K L (i - 1) := by
    -- Move indices `0, 1` (`K, K`) to `k, k + 1` (the end).
    let σ : Equiv.Perm (Fin (k + 2)) :=
      { toFun := fun t => if h : t.1 < k then ⟨t.1 + 2, by omega⟩ else ⟨t.1 - k, by omega⟩
        invFun := fun t => if h : 2 ≤ t.1 then ⟨t.1 - 2, by omega⟩ else ⟨t.1 + k, by omega⟩
        left_inv := fun ⟨tv, htv⟩ => by
          ext; dsimp only
          by_cases h1 : tv < k
          · simp only [h1, dite_true]
            have h2 : 2 ≤ tv + 2 := by omega
            simp [h2]
          · simp only [h1, dite_false]
            have h2 : ¬2 ≤ tv - k := by omega
            simp only [h2, dite_false]
            omega
        right_inv := fun ⟨tv, htv⟩ => by
          ext; dsimp only
          by_cases h1 : 2 ≤ tv
          · simp only [h1, dite_true]
            have h2 : tv - 2 < k := by omega
            simp only [h2, dite_true]
            omega
          · simp only [h1, dite_false]
            have h2 : ¬tv + k < k := by omega
            simp only [h2, dite_false]
            omega }
    rw [← multiMixedVolume_comp_equiv KK σ, ← multiMixedVolume_eq_mixedVolume hK hL (by omega)]
    congr 1
    funext ⟨tv, htv⟩
    change KK (σ ⟨tv, htv⟩) = if tv < i - 1 then L else K
    by_cases hlt : tv < k
    · have hσ : σ ⟨tv, htv⟩ = (⟨tv, hlt⟩ : Fin k).succ.succ := by
        ext
        show (if h : tv < k then (⟨tv + 2, by omega⟩ : Fin (k + 2)) else ⟨tv - k, by omega⟩).1 = _
        simp only [hlt, dite_true]
        simp
      rw [hσ]
      simp only [KK, Fin.cons_succ, P, hj_def]
    · have hnot : ¬tv < i - 1 := by omega
      simp only [hnot, ite_false]
      have hσ : σ ⟨tv, htv⟩ = ⟨tv - k, by omega⟩ := by
        show (if h : tv < k then (⟨tv + 2, by omega⟩ : Fin (k + 2)) else ⟨tv - k, by omega⟩) = _
        simp only [hlt, dite_false]
      rw [hσ]
      have hcases : tv - k = 0 ∨ tv - k = 1 := by omega
      rcases hcases with h0 | h1
      · have hfin : (⟨tv - k, by omega⟩ : Fin (k + 2)) = 0 := by ext; exact h0
        rw [hfin]; rfl
      · have hfin : (⟨tv - k, by omega⟩ : Fin (k + 2)) = (0 : Fin (k + 1)).succ := by
          ext; simpa using h1
        rw [hfin]; rfl
  change multiMixedVolume KK * multiMixedVolume LL ≤ multiMixedVolume KL ^ 2 at haf
  rw [hKK, hLL, hKL_eq] at haf
  exact haf

end Theorem615

end PosetSharedMiddle
