import MathProofs.PosetSharedMiddle.ACPP.FacetSystem
import MathProofs.PosetSharedMiddle.ACPP.Ridges
import Mathlib.Logic.Relation

/-!
# Ridge geometry, distinguished facet formula (CP22 Lemma 6.8), positivity (Lemma 6.3), and facet-graph connectivity

This file builds the ridge-level recursion and connectivity machinery of [CP22, §§6.2–6.4] on an
arbitrary `m`-dimensional subspace `W ≤ ℝⁿ`, without assuming simplicity:

* **Ridge geometry**: `ridgeSubspace W u v`, `cosAngle`, `sinAngle`, `cscAngle`, `cotAngle`,
  `ridgeNormal u v`, and `IsRidgePair W m P u v`.
* **[CP22, Lemma 6.6]** (`support_normalFace_ridgeNormal`):
  `h_{F(P, u)}(u⟨uv⟩) = csc θ⟨uv⟩ · h_P(v) − cot θ⟨uv⟩ · h_P(u)`.
* **Ridge–facet bijection** (`facetNormals_facet_eq_image_ridgeNormal`): the facet normals of a
  facet `F(P, u)` inside `facetSubspace W u` are in bijection via `ridgeNormal u` with the
  ridge neighbors `v` of `u`, and `IsRidgePair` is invariant under strong isomorphism
  (`isRidgePair_iff_of_stronglyIsomorphicIn`).
* **[CP22, Lemma 6.8]** (`subspaceMixedVolume_eq_sum_facets`, `subspaceMixedVolume_eq_sum_ridges`):
  the multi-polytope distinguished facet formula
  `V_W(P₀, …, P_m) = (1 / (m + 1)) ∑_{u} h_{P₀}(u) V_{W_u}(F(P₁, u), …, F(P_m, u))`, proved by
  induction on `m` via symmetry of the two-step ridge expansion and `multiForm_coeff_eq_of_eq`.
* **[CP22, Lemma 6.3]** (`subspaceMixedVolume_pos_of_stronglyIsomorphicIn`):
  `V_W(P₁, …, P_m) > 0` for pairwise strongly isomorphic full polytopes in `W`.
* **Facet-graph connectivity** (`facetGraph_connected`): for any `m`-dimensional polytope `P` in
  `W` (`m ≥ 2`), the ridge-adjacency graph on `facetNormals W m P` is connected.

## Sources

[CP22] S. H. Chan, I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1,
§§6.2–6.4 (Lemmas 6.3, 6.6, 6.8, and the connectivity ingredient of Lemma 6.12).
-/

namespace PosetSharedMiddle

open MeasureTheory Set Filter
open scoped Pointwise Classical

/-! ### Ridge geometry and CP22 Lemma 6.6 -/

section RidgeGeometry

/-- The `(m − 2)`-dimensional direction space of a ridge shared by facets with normals `u` and
`v` inside `W`. -/
def ridgeSubspace {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (u v : Fin n → ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  facetSubspace W u ⊓ LinearMap.ker (dotProductBilin ℝ ℝ v)

theorem ridgeSubspace_comm {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (u v : Fin n → ℝ) :
    ridgeSubspace W u v = ridgeSubspace W v u := by
  unfold ridgeSubspace facetSubspace
  exact inf_right_comm W _ _

theorem ridgeSubspace_le_facetSubspace {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (u v : Fin n → ℝ) :
    ridgeSubspace W u v ≤ facetSubspace W u :=
  inf_le_left

/-- Cosine of the angle between two unit normals: `cos θ⟨uv⟩ = ⟨u, v⟩`. -/
def cosAngle {n : ℕ} (u v : Fin n → ℝ) : ℝ := u ⬝ᵥ v

/-- Sine of the angle between two unit normals: `sin θ⟨uv⟩ = √(1 − ⟨u, v⟩²)`. -/
noncomputable def sinAngle {n : ℕ} (u v : Fin n → ℝ) : ℝ := Real.sqrt (1 - (u ⬝ᵥ v) ^ 2)

/-- Cosecant of the angle between two unit normals: `csc θ⟨uv⟩ = (sin θ⟨uv⟩)⁻¹`. -/
noncomputable def cscAngle {n : ℕ} (u v : Fin n → ℝ) : ℝ := (sinAngle u v)⁻¹

/-- Cotangent of the angle between two unit normals: `cot θ⟨uv⟩ = cos θ⟨uv⟩ / sin θ⟨uv⟩`. -/
noncomputable def cotAngle {n : ℕ} (u v : Fin n → ℝ) : ℝ := cosAngle u v / sinAngle u v

/-- The unit outer normal of the facet `F(P, u)` at its ridge `F(P, u) ∩ F(P, v)`:
`u⟨uv⟩ = csc θ⟨uv⟩ · v − cot θ⟨uv⟩ · u`. -/
noncomputable def ridgeNormal {n : ℕ} (u v : Fin n → ℝ) : Fin n → ℝ :=
  cscAngle u v • v - cotAngle u v • u

theorem cosAngle_comm {n : ℕ} (u v : Fin n → ℝ) : cosAngle u v = cosAngle v u :=
  dotProduct_comm u v

theorem sinAngle_comm {n : ℕ} (u v : Fin n → ℝ) : sinAngle u v = sinAngle v u := by
  unfold sinAngle
  rw [dotProduct_comm u v]

theorem cscAngle_comm {n : ℕ} (u v : Fin n → ℝ) : cscAngle u v = cscAngle v u := by
  unfold cscAngle
  rw [sinAngle_comm]

theorem cotAngle_comm {n : ℕ} (u v : Fin n → ℝ) : cotAngle u v = cotAngle v u := by
  unfold cotAngle
  rw [cosAngle_comm, sinAngle_comm]

theorem dot_sq_lt_one_of_unit {n : ℕ} {u v : Fin n → ℝ} (hu1 : u ⬝ᵥ u = 1) (hv1 : v ⬝ᵥ v = 1)
    (hne : v ≠ u) (hneneg : v ≠ -u) : (u ⬝ᵥ v) ^ 2 < 1 := by
  set w := v - (u ⬝ᵥ v) • u with hw_def
  have hww : w ⬝ᵥ w = 1 - (u ⬝ᵥ v) ^ 2 := by
    rw [hw_def, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hv1, hu1, dotProduct_comm v u]
    ring
  have hnn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have hwne : w ≠ 0 := by
    intro hw0
    have hveq : v = (u ⬝ᵥ v) • u := sub_eq_zero.mp hw0
    have hsq : (u ⬝ᵥ v) ^ 2 = 1 := by
      have h1 : v ⬝ᵥ v = (u ⬝ᵥ v) ^ 2 * (u ⬝ᵥ u) := by
        conv_lhs => rw [hveq]
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hv1, hu1, mul_one] at h1
      exact h1.symm
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · rw [h1, one_smul] at hveq
      exact hne hveq
    · rw [hm1, neg_one_smul] at hveq
      exact hneneg hveq
  have hpos : 0 < w ⬝ᵥ w := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hwne
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (w j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  linarith

theorem sinAngle_pos_of_unit {n : ℕ} {u v : Fin n → ℝ} (hu1 : u ⬝ᵥ u = 1) (hv1 : v ⬝ᵥ v = 1)
    (hne : v ≠ u) (hneneg : v ≠ -u) : 0 < sinAngle u v :=
  Real.sqrt_pos.mpr (sub_pos.mpr (dot_sq_lt_one_of_unit hu1 hv1 hne hneneg))

theorem sinAngle_sq_add_cosAngle_sq {n : ℕ} {u v : Fin n → ℝ} (hu1 : u ⬝ᵥ u = 1)
    (hv1 : v ⬝ᵥ v = 1) (hne : v ≠ u) (hneneg : v ≠ -u) :
    sinAngle u v ^ 2 + cosAngle u v ^ 2 = 1 := by
  have hlt := dot_sq_lt_one_of_unit hu1 hv1 hne hneneg
  unfold sinAngle cosAngle
  rw [Real.sq_sqrt (by linarith)]
  ring

theorem cscAngle_pos_of_unit {n : ℕ} {u v : Fin n → ℝ} (hu1 : u ⬝ᵥ u = 1) (hv1 : v ⬝ᵥ v = 1)
    (hne : v ≠ u) (hneneg : v ≠ -u) : 0 < cscAngle u v :=
  inv_pos.mpr (sinAngle_pos_of_unit hu1 hv1 hne hneneg)

theorem ridgeNormal_dot_left {n : ℕ} {u v : Fin n → ℝ} (hu1 : u ⬝ᵥ u = 1) :
    u ⬝ᵥ ridgeNormal u v = 0 := by
  unfold ridgeNormal cscAngle cotAngle cosAngle
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu1]
  ring

theorem ridgeNormal_mem_facetSubspace {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {u v : Fin n → ℝ} (huW : u ∈ W) (hvW : v ∈ W) (hu1 : u ⬝ᵥ u = 1) :
    ridgeNormal u v ∈ facetSubspace W u := by
  refine ⟨W.sub_mem (W.smul_mem _ hvW) (W.smul_mem _ huW), ?_⟩
  show u ⬝ᵥ ridgeNormal u v = 0
  exact ridgeNormal_dot_left hu1

theorem ridgeNormal_dot_self {n : ℕ} {u v : Fin n → ℝ} (hu1 : u ⬝ᵥ u = 1) (hv1 : v ⬝ᵥ v = 1)
    (hne : v ≠ u) (hneneg : v ≠ -u) :
    ridgeNormal u v ⬝ᵥ ridgeNormal u v = 1 := by
  have hs : sinAngle u v ≠ 0 := (sinAngle_pos_of_unit hu1 hv1 hne hneneg).ne'
  have hsc := sinAngle_sq_add_cosAngle_sq hu1 hv1 hne hneneg
  unfold ridgeNormal cscAngle cotAngle
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hu1, hv1, dotProduct_comm v u]
  change (sinAngle u v)⁻¹ * ((sinAngle u v)⁻¹ * 1) -
      cosAngle u v / sinAngle u v * ((sinAngle u v)⁻¹ * cosAngle u v) -
      (cosAngle u v / sinAngle u v * ((sinAngle u v)⁻¹ * cosAngle u v) -
        cosAngle u v / sinAngle u v * (cosAngle u v / sinAngle u v * 1)) = 1
  field_simp [hs]
  linarith

theorem eq_cos_smul_add_sin_smul_ridgeNormal {n : ℕ} {u v : Fin n → ℝ}
    (hu1 : u ⬝ᵥ u = 1) (hv1 : v ⬝ᵥ v = 1) (hne : v ≠ u) (hneneg : v ≠ -u) :
    v = cosAngle u v • u + sinAngle u v • ridgeNormal u v := by
  have hs : sinAngle u v ≠ 0 := (sinAngle_pos_of_unit hu1 hv1 hne hneneg).ne'
  unfold ridgeNormal cscAngle cotAngle
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp [hs]
  ring

theorem facetSubspace_ridgeNormal {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {u v : Fin n → ℝ}
    (hu1 : u ⬝ᵥ u = 1) (hv1 : v ⬝ᵥ v = 1) (hne : v ≠ u) (hneneg : v ≠ -u) :
    facetSubspace (facetSubspace W u) (ridgeNormal u v) = ridgeSubspace W u v := by
  have hcsc : cscAngle u v ≠ 0 := (cscAngle_pos_of_unit hu1 hv1 hne hneneg).ne'
  ext x
  simp only [facetSubspace, ridgeSubspace, Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨hxW, hxu⟩, hxr⟩
    refine ⟨⟨hxW, hxu⟩, ?_⟩
    change v ⬝ᵥ x = 0
    have hxu' : u ⬝ᵥ x = 0 := hxu
    have hxr' : ridgeNormal u v ⬝ᵥ x = 0 := hxr
    rw [ridgeNormal, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      hxu', mul_zero, sub_zero] at hxr'
    exact (mul_eq_zero.mp hxr').resolve_left hcsc
  · rintro ⟨⟨hxW, hxu⟩, hxv⟩
    refine ⟨⟨hxW, hxu⟩, ?_⟩
    change ridgeNormal u v ⬝ᵥ x = 0
    have hxu' : u ⬝ᵥ x = 0 := hxu
    have hxv' : v ⬝ᵥ x = 0 := hxv
    rw [ridgeNormal, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      hxu', hxv', mul_zero, mul_zero, sub_self]

/-- Two unit facet normals `u, v` of an `m`-dimensional polytope `P` in `W` form a **ridge pair**
(`(u, v) ∈ J` in [CP22, §6.2–6.3]) if both belong to `facetNormals W m P` and their shared face
`F(P, u) ∩ F(P, v)` is nonempty and has affine dimension `m − 2`. -/
def IsRidgePair {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (m : ℕ) (P : Set (Fin n → ℝ))
    (u v : Fin n → ℝ) : Prop :=
  u ∈ facetNormals W m P ∧ v ∈ facetNormals W m P ∧
    (normalFace P u ∩ normalFace P v).Nonempty ∧
    Module.finrank ℝ (vectorSpan ℝ (normalFace P u ∩ normalFace P v)) = m - 2

theorem IsRidgePair.symm {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    {u v : Fin n → ℝ} (h : IsRidgePair W m P u v) : IsRidgePair W m P v u := by
  refine ⟨h.2.1, h.1, ?_, ?_⟩
  · simpa [Set.inter_comm] using h.2.2.1
  · rw [Set.inter_comm]; exact h.2.2.2

theorem IsRidgePair.ne {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsFullPolytopeIn W m P) (hm : 2 ≤ m) {u v : Fin n → ℝ}
    (h : IsRidgePair W m P u v) : v ≠ u := by
  intro heq
  subst heq
  have hu := (mem_facetNormals hP (by omega)).mp h.1
  have hdim := h.2.2.2
  rw [Set.inter_self, hu.2.2] at hdim
  omega

theorem IsRidgePair.ne_neg {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsFullPolytopeIn W m P) (hm : 2 ≤ m) {u v : Fin n → ℝ}
    (h : IsRidgePair W m P u v) : v ≠ -u := by
  intro heq
  subst heq
  have hu := (mem_facetNormals hP (by omega)).mp h.1
  obtain ⟨x, hxu, hxnu⟩ := h.2.2.1
  have hconst : ∀ y ∈ P, u ⬝ᵥ y = u ⬝ᵥ x := by
    intro y hy
    have h1 : u ⬝ᵥ y ≤ u ⬝ᵥ x := hxu.2 y hy
    have h2 : (-u) ⬝ᵥ y ≤ (-u) ⬝ᵥ x := hxnu.2 y hy
    rw [neg_dotProduct, neg_dotProduct] at h2
    linarith
  have hle : W ≤ LinearMap.ker (dotProductBilin ℝ ℝ u) := by
    rw [← hP.2.1]
    intro y hy
    rw [LinearMap.mem_ker]
    exact dotProduct_eq_zero_of_mem_vectorSpan hconst y hy
  have hu0 : u ⬝ᵥ u = 0 := hle hu.1
  linarith [hu.2.1]

theorem IsRidgePair.sinAngle_pos {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsFullPolytopeIn W m P) (hm : 2 ≤ m) {u v : Fin n → ℝ}
    (h : IsRidgePair W m P u v) : 0 < sinAngle u v :=
  sinAngle_pos_of_unit ((mem_facetNormals hP (by omega)).mp h.1).2.1
    ((mem_facetNormals hP (by omega)).mp h.2.1).2.1 (h.ne hP hm) (h.ne_neg hP hm)

theorem IsRidgePair.cscAngle_pos {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsFullPolytopeIn W m P) (hm : 2 ≤ m) {u v : Fin n → ℝ}
    (h : IsRidgePair W m P u v) : 0 < cscAngle u v :=
  inv_pos.mpr (h.sinAngle_pos hP hm)

/-- On the facet `F(P, u)`, maximizing `ridgeNormal u v` selects the ridge `F(P, u) ∩ F(P, v)`. -/
theorem normalFace_ridgeNormal_eq_inter {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 2 ≤ m) {u v : Fin n → ℝ}
    (h : IsRidgePair W m P u v) :
    normalFace (normalFace P u) (ridgeNormal u v) = normalFace P u ∩ normalFace P v := by
  have hcsc : 0 < cscAngle u v := h.cscAngle_pos hP hm
  obtain ⟨x, hxu, hxv⟩ := h.2.2.1
  rw [← normalFace_normalFace_eq_inter hxu hxv]
  ext z
  simp only [normalFace, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hzF, hzmax⟩
    refine ⟨hzF, fun y hyF => ?_⟩
    have h1 := hzmax y hyF
    rw [ridgeNormal, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      dotProduct_eq_of_mem_normalFace hyF hzF] at h1
    have h2 : cscAngle u v * (v ⬝ᵥ y) ≤ cscAngle u v * (v ⬝ᵥ z) := by linarith
    exact (mul_le_mul_iff_right₀ hcsc).mp h2
  · rintro ⟨hzF, hzmax⟩
    refine ⟨hzF, fun y hyF => ?_⟩
    rw [ridgeNormal, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      dotProduct_eq_of_mem_normalFace hyF hzF]
    have h1 := mul_le_mul_of_nonneg_left (hzmax y hyF) hcsc.le
    linarith

/-- **[CP22, Lemma 6.6]**: for a ridge pair `(u, v)` of `P`,
`h_{F(P, u)}(ridgeNormal u v) = cscAngle u v * h_P(v) - cotAngle u v * h_P(u)`. -/
theorem support_normalFace_ridgeNormal {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 2 ≤ m) {u v : Fin n → ℝ}
    (h : IsRidgePair W m P u v) :
    support (normalFace P u) (ridgeNormal u v) =
      cscAngle u v * support P v - cotAngle u v * support P u := by
  have hcsc : 0 < cscAngle u v := h.cscAngle_pos hP hm
  obtain ⟨x, hxu, hxv⟩ := h.2.2.1
  have h1 : ridgeNormal u v = cscAngle u v • (v - cosAngle u v • u) := by
    unfold ridgeNormal cscAngle cotAngle
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hFne : (normalFace P u).Nonempty := ⟨x, hxu⟩
  have hFcpt : IsCompact (normalFace P u) := isCompact_normalFace hP.1.isConvexBody.2.1 u
  obtain ⟨z, hzF, hz⟩ := exists_support_eq hFcpt hFne (v - cosAngle u v • u)
  have hsmul : support (normalFace P u) (cscAngle u v • (v - cosAngle u v • u)) =
      cscAngle u v * support (normalFace P u) (v - cosAngle u v • u) := by
    have hmax : ∀ y ∈ normalFace P u,
        (cscAngle u v • (v - cosAngle u v • u)) ⬝ᵥ y ≤
          (cscAngle u v • (v - cosAngle u v • u)) ⬝ᵥ z := by
      intro y hy
      rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ hcsc.le
      rw [hz]
      exact le_support hFcpt hy
    rw [support_eq_of_isMax hzF hmax, smul_dotProduct, smul_eq_mul, hz]
  rw [h1, hsmul,
    support_normalFace_sub_smul_of_mem hP.1.isConvexBody.2.1 hP.1.isConvexBody.1 hxu hxv]
  unfold cscAngle cotAngle
  ring

/-- If `(u, v)` is a ridge pair of `P`, then `ridgeNormal u v` is a unit facet normal of the
facet `F(P, u)` inside `facetSubspace W u`. -/
theorem ridgeNormal_mem_facetNormals_facet {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 2 ≤ m) {u v : Fin n → ℝ}
    (h : IsRidgePair W m P u v) :
    ridgeNormal u v ∈ facetNormals (facetSubspace W u) (m - 1) (normalFace P u) := by
  have hu := (mem_facetNormals hP (by omega)).mp h.1
  have hv := (mem_facetNormals hP (by omega)).mp h.2.1
  have hF : IsFullPolytopeIn (facetSubspace W u) (m - 1) (normalFace P u) :=
    isFullPolytopeIn_facet hP (by omega) h.1
  rw [mem_facetNormals hF (by omega)]
  refine ⟨ridgeNormal_mem_facetSubspace hu.1 hv.1 hu.2.1,
    ridgeNormal_dot_self hu.2.1 hv.2.1 (h.ne hP hm) (h.ne_neg hP hm), ?_⟩
  rw [normalFace_ridgeNormal_eq_inter hP hm h, h.2.2.2]
  omega

/-- Every ridge `F(P, u) ∩ F(P, v)` is a full `(m − 2)`-dimensional polytope in
`ridgeSubspace W u v`. -/
theorem isFullPolytopeIn_ridge {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsFullPolytopeIn W m P) (hm : 2 ≤ m) {u v : Fin n → ℝ}
    (h : IsRidgePair W m P u v) :
    IsFullPolytopeIn (ridgeSubspace W u v) (m - 2) (normalFace P u ∩ normalFace P v) := by
  have hu := (mem_facetNormals hP (by omega)).mp h.1
  have hv := (mem_facetNormals hP (by omega)).mp h.2.1
  have hF := isFullPolytopeIn_facet hP (by omega) h.1
  have hw := ridgeNormal_mem_facetNormals_facet hP hm h
  have hG := isFullPolytopeIn_facet hF (by omega) hw
  rw [normalFace_ridgeNormal_eq_inter hP hm h,
    facetSubspace_ridgeNormal hu.2.1 hv.2.1 (h.ne hP hm) (h.ne_neg hP hm)] at hG
  simpa [show m - 1 - 1 = m - 2 by omega] using hG

/-- **Uniqueness of the second facet sharing a ridge normal (across strongly isomorphic
polytopes)**: if `K, L` are strongly isomorphic full `m`-polytopes in `W`, `(u, v)` is a ridge
pair of `K`, `(u, v')` is a ridge pair of `L`, and `ridgeNormal u v = ridgeNormal u v'`, then
`v = v'`. -/
theorem eq_of_ridgeNormal_eq {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {K L : Set (Fin n → ℝ)}
    (hK : IsFullPolytopeIn W m K) (hL : IsFullPolytopeIn W m L) (hm : 2 ≤ m)
    (hKL : StronglyIsomorphicIn W K L) {u v v' : Fin n → ℝ}
    (hv : IsRidgePair W m K u v) (hv' : IsRidgePair W m L u v')
    (heq : ridgeNormal u v = ridgeNormal u v') : v = v' := by
  have hfacEq : facetNormals W m K = facetNormals W m L :=
    facetNormals_eq_of_stronglyIsomorphicIn hKL hK hL (by omega)
  have hu := (mem_facetNormals hK (by omega)).mp hv.1
  have hv1 := (mem_facetNormals hK (by omega)).mp hv.2.1
  have hv'1 := (mem_facetNormals hL (by omega)).mp hv'.2.1
  have hs : 0 < sinAngle u v := hv.sinAngle_pos hK hm
  have hs' : 0 < sinAngle u v' := hv'.sinAngle_pos hL hm
  have hveq := eq_cos_smul_add_sin_smul_ridgeNormal hu.2.1 hv1.2.1 (hv.ne hK hm) (hv.ne_neg hK hm)
  have hv'eq := eq_cos_smul_add_sin_smul_ridgeNormal hu.2.1 hv'1.2.1 (hv'.ne hL hm) (hv'.ne_neg hL hm)
  rw [← heq] at hv'eq
  set c := cosAngle u v
  set s := sinAngle u v
  set c' := cosAngle u v'
  set s' := sinAngle u v'
  rcases lt_trichotomy (s * c' - s' * c) 0 with hlt | hzero | hgt
  · -- `v` is a positive combination of `u` and `v'`
    have hcombo : v = ((s' * c - s * c') / s') • u + (s / s') • v' := by
      have hs'ne : s' ≠ 0 := hs'.ne'
      ext i
      have h1 := congrFun hveq i
      have h2 := congrFun hv'eq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2]
      field_simp [hs'ne]
      ring
    obtain ⟨x, hxu, hxv'⟩ := hv'.2.2.1
    have hFv : normalFace L v = normalFace L u ∩ normalFace L v' := by
      rw [hcombo]
      exact normalFace_smul_add_smul_eq_inter hL.1.isConvexBody.2.1
        (div_pos (by linarith) hs') (div_pos hs hs') hxu hxv'
    have hvL : v ∈ facetNormals W m L := hfacEq ▸ hv.2.1
    have hdim := ((mem_facetNormals hL (by omega)).mp hvL).2.2
    rw [hFv, hv'.2.2.2] at hdim
    omega
  · -- `s * c' = s' * c`, hence `s = s'` and `c = c'`
    have hsc := sinAngle_sq_add_cosAngle_sq hu.2.1 hv1.2.1 (hv.ne hK hm) (hv.ne_neg hK hm)
    have hsc' := sinAngle_sq_add_cosAngle_sq hu.2.1 hv'1.2.1 (hv'.ne hL hm) (hv'.ne_neg hL hm)
    have hsq : s ^ 2 = s' ^ 2 := by
      have h1 : s * c' = s' * c := sub_eq_zero.mp hzero
      have h2 : (s * c') ^ 2 = (s' * c) ^ 2 := congrArg (· ^ 2) h1
      nlinarith
    have hseq : s = s' := by nlinarith
    have hceq : c = c' := by
      have h1 : s * c' = s' * c := sub_eq_zero.mp hzero
      rw [hseq] at h1
      exact (mul_left_cancel₀ hs'.ne' h1).symm
    rw [hveq, hv'eq, hseq, hceq]
  · -- `v'` is a positive combination of `u` and `v`
    have hcombo : v' = ((s * c' - s' * c) / s) • u + (s' / s) • v := by
      have hsne : s ≠ 0 := hs.ne'
      ext i
      have h1 := congrFun hveq i
      have h2 := congrFun hv'eq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2]
      field_simp [hsne]
      ring
    obtain ⟨x, hxu, hxv⟩ := hv.2.2.1
    have hFv' : normalFace K v' = normalFace K u ∩ normalFace K v := by
      rw [hcombo]
      exact normalFace_smul_add_smul_eq_inter hK.1.isConvexBody.2.1
        (div_pos hgt hs) (div_pos hs' hs) hxu hxv
    have hv'K : v' ∈ facetNormals W m K := hfacEq.symm ▸ hv'.2.1
    have hdim := ((mem_facetNormals hK (by omega)).mp hv'K).2.2
    rw [hFv', hv.2.2.2] at hdim
    omega

/-- Every facet normal `w` of a facet `F(P, u)` is `ridgeNormal u v` for some ridge neighbor
`v` of `u`. -/
theorem exists_ridge_of_mem_facetNormals_facet {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 2 ≤ m) {u w : Fin n → ℝ}
    (hu : u ∈ facetNormals W m P)
    (hw : w ∈ facetNormals (facetSubspace W u) (m - 1) (normalFace P u)) :
    ∃ v : Fin n → ℝ, IsRidgePair W m P u v ∧ ridgeNormal u v = w := by
  have huinfo := (mem_facetNormals hP (by omega)).mp hu
  have hF : IsFullPolytopeIn (facetSubspace W u) (m - 1) (normalFace P u) :=
    isFullPolytopeIn_facet hP (by omega) hu
  have hwinfo := (mem_facetNormals hF (by omega)).mp hw
  -- Transport to `Fin m → ℝ` via an orthonormal frame of `W` and apply `exists_second_facet`.
  obtain ⟨f⟩ := exists_orthonormalFrame W hP.2.2
  set K : Set (Fin m → ℝ) := f.coord '' P with hK_def
  have hKpoly : IsPolytope K := hP.1.image f.coord
  have hKint : (interior K).Nonempty :=
    (f.interior_coord_nonempty_iff hP.1.isConvexBody.2.2 hP.1.isConvexBody.1 hP.2.1.le).mpr
      (by rw [hP.2.1, hP.2.2])
  have hFK : normalFace K (f.coord u) = f.coord '' normalFace P u :=
    f.normalFace_coord huinfo.1 P
  have hGK : normalFace (normalFace K (f.coord u)) (f.coord w) =
      f.coord '' normalFace (normalFace P u) w := by
    rw [hFK]
    exact f.normalFace_coord hwinfo.1.1 (normalFace P u)
  have hFdim : Module.finrank ℝ (vectorSpan ℝ (normalFace K (f.coord u))) =
      Fintype.card (Fin m) - 1 := by
    rw [hFK, f.finrank_vectorSpan_coord (hP.2.1 ▸ vectorSpan_subset (normalFace_subset P u)),
      huinfo.2.2, Fintype.card_fin]
  have hGdim : Module.finrank ℝ (vectorSpan ℝ (normalFace (normalFace K (f.coord u)) (f.coord w))) =
      Fintype.card (Fin m) - 2 := by
    rw [hGK, f.finrank_vectorSpan_coord
      (hP.2.1 ▸ vectorSpan_subset ((normalFace_subset _ w).trans (normalFace_subset P u))),
      hwinfo.2.2, Fintype.card_fin]
    omega
  obtain ⟨z, hz0, hGeq, hzdim, yK, hyKz, hyKu⟩ :=
    exists_second_facet hKpoly hKint (by simpa using hm) hFdim hGdim
  -- Pull `z` back to `W` and normalize it to a unit vector `v ∈ W`.
  set zW : Fin n → ℝ := f.embed z with hzW_def
  have hzWmem : zW ∈ W := f.embed_mem z
  have hzz : 0 < zW ⬝ᵥ zW := by
    rw [hzW_def, f.dot_embed]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz0
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (z j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  set r : ℝ := Real.sqrt (zW ⬝ᵥ zW) with hr_def
  have hrpos : 0 < r := Real.sqrt_pos.mpr hzz
  set v : Fin n → ℝ := r⁻¹ • zW with hv_def
  have hvW : v ∈ W := W.smul_mem _ hzWmem
  have hv1 : v ⬝ᵥ v = 1 := by
    rw [hv_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsq : r ^ 2 = zW ⬝ᵥ zW := Real.sq_sqrt hzz.le
    have hrne : r ≠ 0 := hrpos.ne'
    field_simp [hrne]
    linarith
  have hcoordv : f.coord v = r⁻¹ • z := by
    rw [hv_def, map_smul, hzW_def, f.coord_embed]
  have hFvK : normalFace K (f.coord v) = normalFace K z := by
    rw [hcoordv]
    exact normalFace_smul K z (inv_pos.mpr hrpos)
  have hFvdim : Module.finrank ℝ (vectorSpan ℝ (normalFace P v)) = m - 1 := by
    have h1 := f.finrank_vectorSpan_coord (hP.2.1 ▸ vectorSpan_subset (normalFace_subset P v))
    rw [← f.normalFace_coord hvW P, ← hK_def, hFvK, hzdim, Fintype.card_fin] at h1
    exact h1.symm
  have hvfac : v ∈ facetNormals W m P :=
    (mem_facetNormals hP (by omega)).mpr ⟨hvW, hv1, hFvdim⟩
  -- Pull back `G = F(P, u) ∩ F(P, v)` via injectivity of `f.coord` on `P`.
  have hPsub : ∀ a ∈ P, ∀ b ∈ P, f.coord a = f.coord b → a = b := by
    intro a ha b hb hab
    have hdiff : a - b ∈ W := by
      rw [← hP.2.1]
      exact vsub_mem_vectorSpan ℝ ha hb
    have h0 : f.coord (a - b) = 0 := by rw [map_sub, hab, sub_self]
    exact sub_eq_zero.mp ((f.coord_eq_zero_iff hdiff).mp h0)
  have hGeqP : normalFace (normalFace P u) w = normalFace P u ∩ normalFace P v := by
    ext x
    constructor
    · intro hx
      have hxP : x ∈ P := (normalFace_subset P u) ((normalFace_subset _ w) hx)
      have hfx : f.coord x ∈ normalFace K (f.coord u) ∩ normalFace K z := by
        rw [← hGeq, hGK]
        exact ⟨x, hx, rfl⟩
      refine ⟨(normalFace_subset _ w) hx, ?_⟩
      have hfxv : f.coord x ∈ f.coord '' normalFace P v := by
        rw [← f.normalFace_coord hvW P, ← hK_def, hFvK]
        exact hfx.2
      obtain ⟨x', hx'v, hx'eq⟩ := hfxv
      exact hPsub x' ((normalFace_subset P v) hx'v) x hxP hx'eq ▸ hx'v
    · rintro ⟨hxu, hxv⟩
      have hxP : x ∈ P := (normalFace_subset P u) hxu
      have hfx : f.coord x ∈ normalFace K (f.coord u) ∩ normalFace K z := by
        refine ⟨?_, ?_⟩
        · rw [hFK]; exact ⟨x, hxu, rfl⟩
        · rw [← hFvK, hK_def, f.normalFace_coord hvW P]; exact ⟨x, hxv, rfl⟩
      rw [← hGeq, hGK] at hfx
      obtain ⟨x', hx'G, hx'eq⟩ := hfx
      exact hPsub x' ((normalFace_subset P u) ((normalFace_subset _ w) hx'G)) x hxP hx'eq ▸ hx'G
  have hGne : (normalFace P u ∩ normalFace P v).Nonempty := by
    rw [← hGeqP]
    exact normalFace_nonempty (isCompact_normalFace hP.1.isConvexBody.2.1 u)
      (normalFace_nonempty hP.1.isConvexBody.2.1 hP.1.isConvexBody.1 u) w
  have hGdimP : Module.finrank ℝ (vectorSpan ℝ (normalFace P u ∩ normalFace P v)) = m - 2 := by
    rw [← hGeqP, hwinfo.2.2]
    omega
  have hridge : IsRidgePair W m P u v := ⟨hu, hvfac, hGne, hGdimP⟩
  have hrw : ridgeNormal u v = w := by
    have hr_mem := ridgeNormal_mem_facetNormals_facet hP hm hridge
    have hr_info := (mem_facetNormals hF (by omega)).mp hr_mem
    refine eq_of_normalFace_eq_facet hF (by omega) hr_info.1 hwinfo.1 hr_info.2.1 hwinfo.2.1
      hr_info.2.2 ?_
    rw [normalFace_ridgeNormal_eq_inter hP hm hridge, hGeqP]
  exact ⟨v, hridge, hrw⟩

/-- **Ridge–facet bijection**: the facet normals of `F(P, u)` inside `facetSubspace W u` are the
image under `ridgeNormal u` of the ridge neighbors of `u`, and `ridgeNormal u` is injective on
them. -/
theorem facetNormals_facet_eq_image_ridgeNormal {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 2 ≤ m) {u : Fin n → ℝ}
    (hu : u ∈ facetNormals W m P) :
    facetNormals (facetSubspace W u) (m - 1) (normalFace P u) =
      ((facetNormals W m P).filter (fun v => IsRidgePair W m P u v)).image (ridgeNormal u) := by
  classical
  ext w
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · intro hw
    obtain ⟨v, hrv, rfl⟩ := exists_ridge_of_mem_facetNormals_facet hP hm hu hw
    exact ⟨v, ⟨hrv.2.1, hrv⟩, rfl⟩
  · rintro ⟨v, ⟨_, hrv⟩, rfl⟩
    exact ridgeNormal_mem_facetNormals_facet hP hm hrv

theorem injOn_ridgeNormal {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsFullPolytopeIn W m P) (hm : 2 ≤ m) {u : Fin n → ℝ} :
    Set.InjOn (ridgeNormal u)
      (((facetNormals W m P).filter (fun v => IsRidgePair W m P u v) : Finset (Fin n → ℝ)) :
        Set (Fin n → ℝ)) := by
  intro v₁ hv₁ v₂ hv₂ heq
  have h1 : IsRidgePair W m P u v₁ := (Finset.mem_filter.mp hv₁).2
  have h2 : IsRidgePair W m P u v₂ := (Finset.mem_filter.mp hv₂).2
  exact eq_of_ridgeNormal_eq hP hP hm (StronglyIsomorphicIn.refl W P) h1 h2 heq

/-- Strong isomorphism preserves ridge pairs. -/
theorem isRidgePair_iff_of_stronglyIsomorphicIn {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {K L : Set (Fin n → ℝ)} (hK : IsFullPolytopeIn W m K) (hL : IsFullPolytopeIn W m L)
    (hm : 2 ≤ m) (hKL : StronglyIsomorphicIn W K L) (u v : Fin n → ℝ) :
    IsRidgePair W m K u v ↔ IsRidgePair W m L u v := by
  have hdir : ∀ {A B : Set (Fin n → ℝ)}, IsFullPolytopeIn W m A → IsFullPolytopeIn W m B →
      StronglyIsomorphicIn W A B → IsRidgePair W m A u v → IsRidgePair W m B u v := by
    intro A B hA hB hAB huv
    have huA : u ∈ facetNormals W m A := huv.1
    have huB : u ∈ facetNormals W m B :=
      facetNormals_eq_of_stronglyIsomorphicIn hAB hA hB (by omega) ▸ huA
    have hFA := isFullPolytopeIn_facet hA (by omega) huA
    have hFB := isFullPolytopeIn_facet hB (by omega) huB
    have hFAB : StronglyIsomorphicIn (facetSubspace W u) (normalFace A u) (normalFace B u) :=
      hAB.face hA hB u
    have hwA : ridgeNormal u v ∈ facetNormals (facetSubspace W u) (m - 1) (normalFace A u) :=
      ridgeNormal_mem_facetNormals_facet hA hm huv
    have hwB : ridgeNormal u v ∈ facetNormals (facetSubspace W u) (m - 1) (normalFace B u) :=
      facetNormals_eq_of_stronglyIsomorphicIn hFAB hFA hFB (by omega) ▸ hwA
    obtain ⟨v', hv'B, hreq⟩ := exists_ridge_of_mem_facetNormals_facet hB hm huB hwB
    have hvv' : v = v' := eq_of_ridgeNormal_eq hA hB hm hAB huv hv'B hreq.symm
    exact hvv' ▸ hv'B
  exact ⟨hdir hK hL hKL, hdir hL hK hKL.symm⟩

/-- Strongly isomorphic polytopes have strongly isomorphic ridges. -/
theorem StronglyIsomorphicIn.ridge {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {K L : Set (Fin n → ℝ)} (hKL : StronglyIsomorphicIn W K L)
    (hK : IsFullPolytopeIn W m K) (hL : IsFullPolytopeIn W m L) (hm : 2 ≤ m)
    {u v : Fin n → ℝ} (huv : IsRidgePair W m K u v) :
    StronglyIsomorphicIn (ridgeSubspace W u v)
      (normalFace K u ∩ normalFace K v) (normalFace L u ∩ normalFace L v) := by
  have huvL : IsRidgePair W m L u v :=
    (isRidgePair_iff_of_stronglyIsomorphicIn hK hL hm hKL u v).mp huv
  have huK := (mem_facetNormals hK (by omega)).mp huv.1
  have hvK := (mem_facetNormals hK (by omega)).mp huv.2.1
  have hFK := isFullPolytopeIn_facet hK (by omega) huv.1
  have hFL := isFullPolytopeIn_facet hL (by omega) huvL.1
  have hFKL := hKL.face hK hL u
  have hGKL := hFKL.face hFK hFL (ridgeNormal u v)
  rw [normalFace_ridgeNormal_eq_inter hK hm huv, normalFace_ridgeNormal_eq_inter hL hm huvL,
    facetSubspace_ridgeNormal huK.2.1 hvK.2.1 (huv.ne hK hm) (huv.ne_neg hK hm)] at hGKL
  exact hGKL

end RidgeGeometry

/-! ### CP22 Lemma 6.8 (distinguished facet formula) and Lemma 6.3 (positivity) -/

section FacetFormula

/-- Helper: full `Perm (Fin (m + 1))` invariance from tail invariance and swapping `0` with `1`. -/
private theorem perm_invariance_of_tail_and_swap01 {m : ℕ} {α : Type*}
    (U : (Fin (m + 1) → α) → ℝ)
    (htail : ∀ (P : Fin (m + 1) → α) (σ : Equiv.Perm (Fin (m + 1))), σ 0 = 0 → U (P ∘ σ) = U P)
    (hswap : ∀ (h1 : 1 ≤ m) (P : Fin (m + 1) → α),
      U (P ∘ Equiv.swap 0 ⟨1, by omega⟩) = U P) :
    ∀ (P : Fin (m + 1) → α) (σ : Equiv.Perm (Fin (m + 1))), U (P ∘ σ) = U P := by
  intro P σ
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hσ : σ = 1 := by
      ext x
      have hx : x = 0 := by ext; omega
      have hsx : σ x = 0 := by ext; omega
      simp [hx]
    rw [hσ]; rfl
  · have hswap0 : ∀ (j : Fin (m + 1)) (Q : Fin (m + 1) → α),
        U (Q ∘ Equiv.swap 0 j) = U Q := by
      intro j Q
      by_cases hj0 : j = 0
      · subst hj0; simp
      · set e1 : Fin (m + 1) := ⟨1, by omega⟩
        set τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap e1 j
        have hτ0 : τ 0 = 0 := by
          apply Equiv.swap_apply_of_ne_of_ne
          · intro h; exact absurd (congrArg Fin.val h) (by simp [e1])
          · exact Ne.symm hj0
        have hdecomp : Equiv.swap (0 : Fin (m + 1)) j = τ * Equiv.swap 0 e1 * τ := by
          ext x
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, τ]
          by_cases hx0 : x = 0
          · subst hx0
            have h0e : (0 : Fin (m + 1)) ≠ e1 := by
              intro h; exact absurd (congrArg Fin.val h) (by simp [e1])
            rw [Equiv.swap_apply_of_ne_of_ne h0e (Ne.symm hj0), Equiv.swap_apply_left,
              Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases hxj : x = j
            · subst hxj
              rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne (by
                  intro h; exact absurd (congrArg Fin.val h) (by simp [e1])) (Ne.symm hj0)]
            · by_cases hxe : x = e1
              · subst hxe
                rw [Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne hj0 (Ne.symm hxj),
                  Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne hx0 hxj]
              · rw [Equiv.swap_apply_of_ne_of_ne hxe hxj,
                  Equiv.swap_apply_of_ne_of_ne hx0 hxe,
                  Equiv.swap_apply_of_ne_of_ne hxe hxj,
                  Equiv.swap_apply_of_ne_of_ne hx0 hxj]
        have hcomp : Q ∘ Equiv.swap 0 j = ((Q ∘ τ) ∘ Equiv.swap 0 e1) ∘ τ := by
          rw [hdecomp]; rfl
        rw [hcomp, htail _ τ hτ0, hswap hmpos (Q ∘ τ), htail Q τ hτ0]
    set j : Fin (m + 1) := σ 0
    set ρ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j * σ
    have hρ0 : ρ 0 = 0 := by
      simp [ρ, j]
    have hσeq : σ = Equiv.swap 0 j * ρ := by
      simp [ρ, ← mul_assoc]
    have hcomp : P ∘ σ = (P ∘ Equiv.swap 0 j) ∘ ρ := by
      rw [hσeq]; rfl
    rw [hcomp, htail _ ρ hρ0, hswap0 j P]

/-- **[CP22, Lemma 6.8] (distinguished facet formula)**: for `m + 1` pairwise strongly isomorphic
full `(m + 1)`-dimensional polytopes `P₀, …, P_m` in `W`,
`V_W(P₀, …, P_m) = (1 / (m + 1)) ∑_{u ∈ facetNormals W (m + 1) (P 0)} h_{P 0}(u) · V_{W_u}(F(P₁, u), …, F(P_m, u))`. -/
theorem subspaceMixedVolume_eq_sum_facets :
    ∀ (m : ℕ) {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)} (P : Fin (m + 1) → Set (Fin n → ℝ)),
      (∀ k, IsFullPolytopeIn W (m + 1) (P k)) →
      (∀ k, StronglyIsomorphicIn W (P k) (P 0)) →
      subspaceMixedVolume W (m + 1) P =
        ((m + 1 : ℝ))⁻¹ * ∑ u ∈ facetNormals W (m + 1) (P 0),
          support (P 0) u *
            subspaceMixedVolume (facetSubspace W u) m (fun k : Fin m => normalFace (P k.succ) u) := by
  intro m
  induction m with
  | zero =>
      intro n W P hP _
      have h0 : P = fun _ => P 0 := funext fun k => by
        have hk : k = 0 := by ext; omega
        rw [hk]
      rw [h0, subspaceMixedVolume_const W (hP 0).2.2 (hP 0).1]
      rw [subspaceVolume_eq_sum_facets (hP 0) (by omega)]
      simp only [one_div, Nat.cast_zero, zero_add, Nat.cast_one]
      congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      have hF := isFullPolytopeIn_facet (hP 0) (by omega) hu
      have hFdim : Module.finrank ℝ (facetSubspace W u) = 0 := hF.2.2
      rw [subspaceVolume_zero_dim _ hFdim hF.1.isConvexBody.1,
        subspaceMixedVolume_zero_dim _ hFdim]
  | succ m ih =>
      intro n W P hP hiso
      classical
      set F₀ : Finset (Fin n → ℝ) := facetNormals W (m + 2) (P 0) with hF₀_def
      -- Define the distinguished-facet candidate form on tuples from `P`.
      let U : (Fin (m + 2) → Fin (m + 2)) → ℝ := fun α =>
        ((m + 2 : ℝ))⁻¹ * ∑ u ∈ F₀,
          support (P (α 0)) u *
            subspaceMixedVolume (facetSubspace W u) (m + 1)
              (fun k : Fin (m + 1) => normalFace (P (α k.succ)) u)
      -- Helper: any tuple `P ∘ α` has pairwise strongly isomorphic entries with facet set `F₀`.
      have hiso_pair : ∀ a b : Fin (m + 2), StronglyIsomorphicIn W (P a) (P b) := fun a b =>
        (hiso a).trans (hiso b).symm
      -- Symmetry of `U` in the tail `1, …, m + 1`.
      have hU_tail : ∀ (α : Fin (m + 2) → Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2))),
          σ 0 = 0 → U (α ∘ σ) = U α := by
        intro α σ hσ0
        dsimp only [U]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Function.comp_apply, hσ0]
        congr 1
        -- Restrict `σ` to a permutation `τ` of `Fin (m + 1)`.
        have hsucc_ne : ∀ k : Fin (m + 1), σ k.succ ≠ 0 := fun k hk => by
          have := σ.injective (hk.trans hσ0.symm)
          exact Fin.succ_ne_zero k this
        have hpred : ∀ k : Fin (m + 1), ((σ k.succ).pred (hsucc_ne k)).succ = σ k.succ :=
          fun k => Fin.succ_pred _ _
        let τ : Equiv.Perm (Fin (m + 1)) :=
          { toFun := fun k => (σ k.succ).pred (hsucc_ne k)
            invFun := fun k => (σ.symm k.succ).pred (fun hk => by
              have h1 : k.succ = σ 0 := by
                have := congrArg σ hk
                simpa using this
              rw [hσ0] at h1
              exact Fin.succ_ne_zero k h1)
            left_inv := fun k => by
              apply Fin.succ_injective
              rw [Fin.succ_pred, Fin.succ_pred, Equiv.symm_apply_apply]
            right_inv := fun k => by
              apply Fin.succ_injective
              rw [Fin.succ_pred, Fin.succ_pred, Equiv.apply_symm_apply] }
        have hcomp : (fun k : Fin (m + 1) => normalFace (P ((α ∘ σ) k.succ)) u) =
            (fun k : Fin (m + 1) => normalFace (P (α k.succ)) u) ∘ τ := by
          funext k
          change normalFace (P (α (σ k.succ))) u = normalFace (P (α ((σ k.succ).pred (hsucc_ne k)).succ)) u
          rw [Fin.succ_pred]
        rw [hcomp, subspaceMixedVolume_comp_equiv]
      -- Symmetry of `U` under swapping `0` and `1` via the induction hypothesis + ridge bijection.
      have hU_swap : ∀ (h1 : 1 ≤ m + 1) (α : Fin (m + 2) → Fin (m + 2)),
          U (α ∘ Equiv.swap 0 ⟨1, by omega⟩) = U α := by
        intro _ α
        -- Expand `U β` to the double sum over ridge pairs `(u, v)` for any `β`.
        have hexpand : ∀ β : Fin (m + 2) → Fin (m + 2),
            U β = ((m + 2 : ℝ))⁻¹ * ((m + 1 : ℝ))⁻¹ *
              ∑ u ∈ F₀, ∑ v ∈ F₀.filter (fun v => IsRidgePair W (m + 2) (P 0) u v),
                (support (P (β 0)) u * support (P (β 1)) v * cscAngle u v -
                  support (P (β 0)) u * support (P (β 1)) u * cotAngle u v) *
                  subspaceMixedVolume (ridgeSubspace W u v) m
                    (fun k : Fin m => normalFace (P (β k.succ.succ)) u ∩
                      normalFace (P (β k.succ.succ)) v) := by
          intro β
          dsimp only [U]
          rw [mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu_all : ∀ a, u ∈ facetNormals W (m + 2) (P a) := fun a =>
            facetNormals_eq_of_stronglyIsomorphicIn (hiso a).symm (hP 0) (hP a) (by omega) ▸ hu
          have hF_all : ∀ k : Fin (m + 1),
              IsFullPolytopeIn (facetSubspace W u) (m + 1) (normalFace (P (β k.succ)) u) :=
            fun k => isFullPolytopeIn_facet (hP (β k.succ)) (by omega) (hu_all (β k.succ))
          have hF_iso : ∀ k : Fin (m + 1),
              StronglyIsomorphicIn (facetSubspace W u)
                (normalFace (P (β k.succ)) u) (normalFace (P (β 1)) u) := fun k =>
            (hiso_pair (β k.succ) (β 1)).face (hP (β k.succ)) (hP (β 1)) u
          have hih := ih (W := facetSubspace W u)
            (fun k : Fin (m + 1) => normalFace (P (β k.succ)) u) hF_all hF_iso
          -- Rewrite facet normals of `normalFace (P (β 1)) u` as image of ridge neighbors of `u`.
          have hFN_eq : facetNormals (facetSubspace W u) (m + 1) (normalFace (P (β (Fin.succ 0))) u) =
              (F₀.filter (fun v => IsRidgePair W (m + 2) (P 0) u v)).image (ridgeNormal u) := by
            have h1 := facetNormals_eq_of_stronglyIsomorphicIn
              ((hiso (β (Fin.succ 0))).symm.face (hP 0) (hP (β (Fin.succ 0))) u)
              (isFullPolytopeIn_facet (hP 0) (by omega) hu)
              (isFullPolytopeIn_facet (hP (β (Fin.succ 0))) (by omega) (hu_all (β (Fin.succ 0))))
              (by omega)
            have h1' : facetNormals (facetSubspace W u) (m + 1) (normalFace (P 0) u) =
                facetNormals (facetSubspace W u) (m + 1) (normalFace (P (β (Fin.succ 0))) u) :=
              by simpa using h1
            rw [← h1']
            simpa using facetNormals_facet_eq_image_ridgeNormal (hP 0) (by omega) hu
          rw [hih, hFN_eq, Finset.sum_image (injOn_ridgeNormal (hP 0) (by omega))]
          rw [← mul_assoc, mul_comm (support (P (β 0)) u) ((m + 1 : ℝ))⁻¹, mul_assoc,
            Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun v hv => ?_
          have hrv0 : IsRidgePair W (m + 2) (P 0) u v := (Finset.mem_filter.mp hv).2
          have hrv : ∀ a, IsRidgePair W (m + 2) (P a) u v := fun a =>
            (isRidgePair_iff_of_stronglyIsomorphicIn (hP 0) (hP a) (by omega)
              (hiso a).symm u v).mp hrv0
          have huinfo := (mem_facetNormals (hP 0) (by omega)).mp hrv0.1
          have hvinfo := (mem_facetNormals (hP 0) (by omega)).mp hrv0.2.1
          have hsupp : support (normalFace (P (β 1)) u) (ridgeNormal u v) =
              cscAngle u v * support (P (β 1)) v - cotAngle u v * support (P (β 1)) u :=
            support_normalFace_ridgeNormal (hP (β 1)) (by omega) (hrv (β 1))
          have hsub : facetSubspace (facetSubspace W u) (ridgeNormal u v) =
              ridgeSubspace W u v :=
            facetSubspace_ridgeNormal huinfo.2.1 hvinfo.2.1
              (hrv0.ne (hP 0) (by omega)) (hrv0.ne_neg (hP 0) (by omega))
          have hfaces : (fun k : Fin m => normalFace (normalFace (P (β k.succ.succ)) u)
              (ridgeNormal u v)) =
              fun k : Fin m => normalFace (P (β k.succ.succ)) u ∩
                normalFace (P (β k.succ.succ)) v := by
            funext k
            exact normalFace_ridgeNormal_eq_inter (hP (β k.succ.succ)) (by omega)
              (hrv (β k.succ.succ))
          have h01 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := rfl
          simp only [h01]
          rw [hsupp, hsub, hfaces]
          ring
        set α' : Fin (m + 2) → Fin (m + 2) := α ∘ Equiv.swap 0 ⟨1, by omega⟩ with hα'_def
        have hα'0 : α' 0 = α 1 := by
          show α (Equiv.swap (0 : Fin (m + 2)) 1 0) = α 1
          simp
        have hα'1 : α' 1 = α 0 := by
          show α (Equiv.swap (0 : Fin (m + 2)) 1 1) = α 0
          simp
        have hα'tail : ∀ k : Fin m, α' k.succ.succ = α k.succ.succ := by
          intro k
          have hne0 : k.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
          have hne1 : k.succ.succ ≠ (1 : Fin (m + 2)) := by
            intro h
            have hv := congrArg Fin.val h
            simp at hv
          show α (Equiv.swap (0 : Fin (m + 2)) 1 k.succ.succ) = α k.succ.succ
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        rw [hexpand α', hexpand α]
        congr 1
        -- Split each double sum into the `csc` part (symmetric under `u ↔ v`) and the `cot` part
        -- (already symmetric in `0 ↔ 1`).
        set R : Finset ((Fin n → ℝ) × (Fin n → ℝ)) :=
          (F₀ ×ˢ F₀).filter (fun p => IsRidgePair W (m + 2) (P 0) p.1 p.2) with hR_def
        have hsum_R : ∀ f : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
            ∑ u ∈ F₀, ∑ v ∈ F₀.filter (fun v => IsRidgePair W (m + 2) (P 0) u v), f u v =
              ∑ p ∈ R, f p.1 p.2 := by
          intro f
          rw [hR_def, Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_filter]
        rw [hsum_R, hsum_R]
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1
        · -- `csc` part: reindex `(u, v) ↦ (v, u)` on `R`.
          refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro p hp
            rw [hR_def, Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
          · intro p₁ _ p₂ _ heq
            exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
          · intro p hp
            refine ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩
            rw [hR_def, Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
          · intro p _
            simp only [hα'0, hα'1, hα'tail]
            rw [cscAngle_comm p.1 p.2, ridgeSubspace_comm W p.1 p.2]
            have hinter : (fun k : Fin m => normalFace (P (α k.succ.succ)) p.1 ∩
                normalFace (P (α k.succ.succ)) p.2) =
                fun k : Fin m => normalFace (P (α k.succ.succ)) p.2 ∩
                  normalFace (P (α k.succ.succ)) p.1 := by
              funext k; exact Set.inter_comm _ _
            rw [hinter]
            ring
        · -- `cot` part: already symmetric in `P (α 0)` and `P (α 1)`.
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [hα'0, hα'1, hα'tail]
          ring
      have hU_symm : ∀ (α : Fin (m + 2) → Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2))),
          U (α ∘ σ) = U α :=
        perm_invariance_of_tail_and_swap01 U hU_tail hU_swap
      have hV_symm : ∀ (α : Fin (m + 2) → Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2))),
          subspaceMixedVolume W (m + 2) (P ∘ (α ∘ σ)) =
            subspaceMixedVolume W (m + 2) (P ∘ α) := fun α σ =>
        subspaceMixedVolume_comp_equiv W (P ∘ α) σ
      -- Compare `multiForm` of `V` and `U` on every positive weight vector `lam > 0`.
      have hforms : ∀ lam : Fin (m + 2) → ℝ, (∀ k, 0 < lam k) →
          multiForm (m + 2) (m + 2) (fun α => subspaceMixedVolume W (m + 2) (P ∘ α)) lam =
            multiForm (m + 2) (m + 2) U lam := by
        intro lam hlam
        set Q : Set (Fin n → ℝ) := ∑ k : Fin (m + 2), lam k • P k with hQ_def
        have hQ := isFullPolytopeIn_finsetSum_smul (hP 0) hP hiso hlam
        rw [← subspaceVolume_finsetSum_smul_eq_subspaceMixedVolume W (hP 0).2.2
          (fun k => (hP k).1) (fun k => (hlam k).le)]
        rw [← hQ_def, subspaceVolume_eq_sum_facets hQ.1 (by omega)]
        rw [facetNormals_eq_of_stronglyIsomorphicIn hQ.2 hQ.1 (hP 0) (by omega)]
        -- Expand `h_Q(u)` and `vol_{W_u}(F(Q, u))` as multilinear sums in `lam`.
        have hterm : ∀ u ∈ F₀,
            support Q u * subspaceVolume (facetSubspace W u) (normalFace Q u) =
              ∑ α : Fin (m + 2) → Fin (m + 2),
                (support (P (α 0)) u *
                  subspaceMixedVolume (facetSubspace W u) (m + 1)
                    (fun k : Fin (m + 1) => normalFace (P (α k.succ)) u)) *
                  ∏ j : Fin (m + 2), lam (α j) := by
          intro u hu
          have hQu : support Q u = ∑ k : Fin (m + 2), lam k * support (P k) u :=
            support_finsetSum_smul Finset.univ P
              (fun k _ => (hP k).1.isConvexBody.2.1) (fun k _ => (hP k).1.isConvexBody.1)
              lam (fun k _ => hlam k) u
          have hFu : normalFace Q u = ∑ k : Fin (m + 2), lam k • normalFace (P k) u :=
            normalFace_finsetSum_smul Finset.univ P lam (fun k _ => hlam k) u
          have hFdim : Module.finrank ℝ (facetSubspace W u) = m + 1 :=
            (isFullPolytopeIn_facet (hP 0) (by omega) hu).2.2
          have hvolF : subspaceVolume (facetSubspace W u) (normalFace Q u) =
              multiForm (m + 1) (m + 2)
                (fun β => subspaceMixedVolume (facetSubspace W u) (m + 1)
                  (fun k => normalFace (P (β k)) u)) lam := by
            rw [hFu]
            exact subspaceVolume_finsetSum_smul_eq_subspaceMixedVolume (facetSubspace W u) hFdim
              (fun k => isPolytope_normalFace (hP k).1 u) (fun k => (hlam k).le)
          rw [hQu, hvolF, multiForm, Finset.sum_mul_sum]
          rw [← Finset.sum_product']
          refine Finset.sum_bij
            (fun (p : Fin (m + 2) × (Fin (m + 1) → Fin (m + 2))) _ => Fin.cons p.1 p.2)
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ _ p₂ _ heq
            refine Prod.ext ?_ ?_
            · have h0 := congrFun heq 0; simpa using h0
            · funext k; have hk := congrFun heq k.succ; simpa using hk
          · intro α _
            exact ⟨(α 0, fun k => α k.succ), Finset.mem_univ _, by
              funext j; refine Fin.cases ?_ (fun k => ?_) j <;> simp⟩
          · intro p _
            simp only [Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ]
            ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm, one_div, Finset.mul_sum]
        unfold multiForm
        refine Finset.sum_congr rfl fun α _ => ?_
        dsimp only [U]
        rw [← Finset.sum_mul, mul_assoc]
        push_cast
        ring
      have heq := multiForm_coeff_eq_of_eq hV_symm hU_symm hforms id
      have heq' : subspaceMixedVolume W (m + 2) P =
          ((m + 2 : ℝ))⁻¹ * ∑ u ∈ F₀, support (P 0) u *
            subspaceMixedVolume (facetSubspace W u) (m + 1) (fun k => normalFace (P k.succ) u) := by
        simpa [U] using heq
      rw [heq']
      push_cast
      ring

/-- Two-step ridge expansion of `subspaceMixedVolume` for `m + 2` pairwise strongly isomorphic
full `(m + 2)`-dimensional polytopes in `W`. -/
theorem subspaceMixedVolume_eq_sum_ridges {m n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    (P : Fin (m + 2) → Set (Fin n → ℝ))
    (hP : ∀ k, IsFullPolytopeIn W (m + 2) (P k))
    (hiso : ∀ k, StronglyIsomorphicIn W (P k) (P 0)) :
    subspaceMixedVolume W (m + 2) P =
      ((m + 2 : ℝ))⁻¹ * ((m + 1 : ℝ))⁻¹ *
        ∑ u ∈ facetNormals W (m + 2) (P 0),
          ∑ v ∈ (facetNormals W (m + 2) (P 0)).filter (fun v => IsRidgePair W (m + 2) (P 0) u v),
            support (P 0) u * (cscAngle u v * support (P 1) v - cotAngle u v * support (P 1) u) *
              subspaceMixedVolume (ridgeSubspace W u v) m
                (fun k : Fin m => normalFace (P k.succ.succ) u ∩ normalFace (P k.succ.succ) v) := by
  classical
  rw [subspaceMixedVolume_eq_sum_facets (m + 1) P hP hiso, mul_assoc]
  have hcast : ((m + 1 : ℕ) + 1 : ℝ) = (m + 2 : ℝ) := by push_cast; ring
  rw [hcast]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu_all : ∀ a, u ∈ facetNormals W (m + 2) (P a) := fun a =>
    facetNormals_eq_of_stronglyIsomorphicIn (hiso a).symm (hP 0) (hP a) (by omega) ▸ hu
  have hF_all : ∀ k : Fin (m + 1),
      IsFullPolytopeIn (facetSubspace W u) (m + 1) (normalFace (P k.succ) u) :=
    fun k => isFullPolytopeIn_facet (hP k.succ) (by omega) (hu_all k.succ)
  have hF_iso : ∀ k : Fin (m + 1),
      StronglyIsomorphicIn (facetSubspace W u)
        (normalFace (P k.succ) u) (normalFace (P 1) u) := fun k =>
    ((hiso k.succ).trans (hiso 1).symm).face (hP k.succ) (hP 1) u
  have hih := subspaceMixedVolume_eq_sum_facets m (W := facetSubspace W u)
    (fun k : Fin (m + 1) => normalFace (P k.succ) u) hF_all hF_iso
  have hFN_eq : facetNormals (facetSubspace W u) (m + 1) (normalFace (P (Fin.succ 0)) u) =
      ((facetNormals W (m + 2) (P 0)).filter (fun v => IsRidgePair W (m + 2) (P 0) u v)).image
        (ridgeNormal u) := by
    have h1 := facetNormals_eq_of_stronglyIsomorphicIn
      ((hiso (Fin.succ 0)).symm.face (hP 0) (hP (Fin.succ 0)) u)
      (isFullPolytopeIn_facet (hP 0) (by omega) hu)
      (isFullPolytopeIn_facet (hP (Fin.succ 0)) (by omega) (hu_all (Fin.succ 0))) (by omega)
    have h1' : facetNormals (facetSubspace W u) (m + 1) (normalFace (P 0) u) =
        facetNormals (facetSubspace W u) (m + 1) (normalFace (P (Fin.succ 0)) u) := by
      simpa using h1
    rw [← h1']
    simpa using facetNormals_facet_eq_image_ridgeNormal (hP 0) (by omega) hu
  rw [hih, hFN_eq, Finset.sum_image (injOn_ridgeNormal (hP 0) (by omega))]
  rw [← mul_assoc, mul_comm (support (P 0) u) ((m + 1 : ℝ))⁻¹, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  have hrv0 : IsRidgePair W (m + 2) (P 0) u v := (Finset.mem_filter.mp hv).2
  have hrv : ∀ a, IsRidgePair W (m + 2) (P a) u v := fun a =>
    (isRidgePair_iff_of_stronglyIsomorphicIn (hP 0) (hP a) (by omega) (hiso a).symm u v).mp hrv0
  have huinfo := (mem_facetNormals (hP 0) (by omega)).mp hrv0.1
  have hvinfo := (mem_facetNormals (hP 0) (by omega)).mp hrv0.2.1
  have hsupp := support_normalFace_ridgeNormal (hP 1) (by omega) (hrv 1)
  have hsub := facetSubspace_ridgeNormal (W := W) huinfo.2.1 hvinfo.2.1
    (hrv0.ne (hP 0) (by omega)) (hrv0.ne_neg (hP 0) (by omega))
  have hfaces : (fun k : Fin m => normalFace (normalFace (P k.succ.succ) u) (ridgeNormal u v)) =
      fun k : Fin m => normalFace (P k.succ.succ) u ∩ normalFace (P k.succ.succ) v := by
    funext k
    exact normalFace_ridgeNormal_eq_inter (hP k.succ.succ) (by omega) (hrv k.succ.succ)
  have h01 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := rfl
  simp only [h01]
  rw [hsupp, hsub, hfaces]
  ring

/-- If `0` lies in the relative interior of `P` in `W`, then `h_P(u) > 0` for every nonzero
`u ∈ W`. -/
theorem support_pos_of_memRelInt_zero {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (h0 : MemRelInt W hP.2.2 P 0)
    {u : Fin n → ℝ} (huW : u ∈ W) (hu0 : u ≠ 0) : 0 < support P u := by
  obtain ⟨f⟩ := exists_orthonormalFrame W hP.2.2
  have hf0 : (0 : Fin m → ℝ) ∈ interior (f.coord '' P) := by
    simpa [map_zero] using (memRelInt_iff_of_frame hP.2.2 f).mp h0
  have hfu0 : f.coord u ≠ 0 := mt (f.coord_eq_zero_iff huW).mp hu0
  rw [← f.support_coord huW P]
  exact support_pos_of_mem_interior (hP.1.image f.coord).isConvexBody.2.1
    (hP.1.image f.coord).isConvexBody.1 hf0 hfu0

/-- **[CP22, Lemma 6.3] (positivity of mixed volumes)**: for `m` pairwise strongly isomorphic full
`m`-dimensional polytopes in `W`, `V_W(P₁, …, P_m) > 0`. -/
theorem subspaceMixedVolume_pos_of_stronglyIsomorphicIn :
    ∀ (m : ℕ) {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}, Module.finrank ℝ W = m →
      ∀ (P : Fin m → Set (Fin n → ℝ)),
      (∀ k, IsFullPolytopeIn W m (P k)) →
      (∀ j k, StronglyIsomorphicIn W (P j) (P k)) →
      0 < subspaceMixedVolume W m P := by
  intro m
  induction m with
  | zero =>
      intro n W hm P _ _
      rw [subspaceMixedVolume_zero_dim W hm P]
      exact zero_lt_one
  | succ m ih =>
      intro n W _ P hP hiso
      -- Translate `P 0` so that `0` lies in its relative interior in `W`.
      obtain ⟨p₀, hp₀P, hp₀int⟩ := exists_memRelInt (hP 0)
      let shift : Fin (m + 1) → Fin n → ℝ := fun k => if k = 0 then -p₀ else 0
      let Q : Fin (m + 1) → Set (Fin n → ℝ) := fun k => P k + {shift k}
      have hQ0 : Q 0 = P 0 + {-p₀} := by simp [Q, shift]
      have hQ_full : ∀ k, IsFullPolytopeIn W (m + 1) (Q k) := fun k => (hP k).add_singleton (shift k)
      have hQ_iso : ∀ k, StronglyIsomorphicIn W (Q k) (Q 0) := fun k =>
        (hiso k 0).add_singleton (shift k) (shift 0)
      have h0int : MemRelInt W (hQ_full 0).2.2 (Q 0) 0 := by
        simpa [hQ0] using memRelInt_add_singleton (hP 0).2.2 hp₀int
      rw [← subspaceMixedVolume_add_singleton W P shift]
      change 0 < subspaceMixedVolume W (m + 1) Q
      rw [subspaceMixedVolume_eq_sum_facets m Q hQ_full hQ_iso]
      refine mul_pos (by positivity) ?_
      obtain ⟨u₀, hu₀⟩ := facetNormals_nonempty (hQ_full 0) (by omega)
      refine Finset.sum_pos' (fun u hu => ?_) ⟨u₀, hu₀, ?_⟩
      · have huinfo := (mem_facetNormals (hQ_full 0) (by omega)).mp hu
        have hsupp : 0 < support (Q 0) u :=
          support_pos_of_memRelInt_zero (hQ_full 0) h0int huinfo.1
            (facetNormals_ne_zero (hQ_full 0) (by omega) hu)
        have hmv : 0 ≤ subspaceMixedVolume (facetSubspace W u) m
            (fun k : Fin m => normalFace (Q k.succ) u) :=
          subspaceMixedVolume_nonneg _ fun k => isPolytope_normalFace (hQ_full k.succ).1 u
        exact mul_nonneg hsupp.le hmv
      · have huinfo := (mem_facetNormals (hQ_full 0) (by omega)).mp hu₀
        have hsupp : 0 < support (Q 0) u₀ :=
          support_pos_of_memRelInt_zero (hQ_full 0) h0int huinfo.1
            (facetNormals_ne_zero (hQ_full 0) (by omega) hu₀)
        have hu_all : ∀ k : Fin m, u₀ ∈ facetNormals W (m + 1) (Q k.succ) := fun k =>
          facetNormals_eq_of_stronglyIsomorphicIn (hQ_iso k.succ).symm (hQ_full 0) (hQ_full k.succ)
            (by omega) ▸ hu₀
        have hF_full : ∀ k : Fin m,
            IsFullPolytopeIn (facetSubspace W u₀) m (normalFace (Q k.succ) u₀) := fun k =>
          isFullPolytopeIn_facet (hQ_full k.succ) (by omega) (hu_all k)
        have hF_iso : ∀ j k : Fin m,
            StronglyIsomorphicIn (facetSubspace W u₀)
              (normalFace (Q j.succ) u₀) (normalFace (Q k.succ) u₀) := fun j k =>
          ((hQ_iso j.succ).trans (hQ_iso k.succ).symm).face (hQ_full j.succ) (hQ_full k.succ) u₀
        have hFdim : Module.finrank ℝ (facetSubspace W u₀) = m :=
          (isFullPolytopeIn_facet (hQ_full 0) (by omega) hu₀).2.2
        exact mul_pos hsupp (ih hFdim _ hF_full hF_iso)

end FacetFormula

/-! ### Facet-graph connectivity (ingredient of CP22 Lemma 6.12) -/

section FacetConnectivity

/-- Every proper submodule of `ℝᵐ` has a nonzero orthogonal vector. -/
private theorem exists_orth_ne_zero_of_finrank_lt {m : ℕ} {S : Submodule ℝ (Fin m → ℝ)}
    (hS : Module.finrank ℝ S < m) :
    ∃ z : Fin m → ℝ, z ≠ 0 ∧ ∀ x ∈ S, z ⬝ᵥ x = 0 := by
  obtain ⟨f⟩ := exists_orthonormalFrame S rfl
  have hne : S ≠ ⊤ := fun h => by
    rw [h, finrank_top, finrank_fin_fun] at hS
    omega
  obtain ⟨v, hv⟩ : ∃ v : Fin m → ℝ, v ∉ S := by
    by_contra hall
    push Not at hall
    exact hne (eq_top_iff.mpr fun x _ => hall x)
  refine ⟨v - f.embed (f.coord v), fun h0 => hv (sub_eq_zero.mp h0 ▸ f.embed_mem _), fun x hx => ?_⟩
  rw [dotProduct_comm]
  exact f.sub_embed_coord_orth v hx

/-- The complement of an affine hyperplane `{y | w ⬝ᵥ y = r}` (`w ≠ 0`) is open and dense. -/
private theorem isOpen_and_dense_dotProduct_ne {d : ℕ} {w : Fin d → ℝ} (hw : w ≠ 0) (r : ℝ) :
    IsOpen {y : Fin d → ℝ | w ⬝ᵥ y ≠ r} ∧ Dense {y : Fin d → ℝ | w ⬝ᵥ y ≠ r} := by
  have hcont : Continuous fun y : Fin d → ℝ => w ⬝ᵥ y := by
    simp only [dotProduct]
    fun_prop
  refine ⟨isOpen_ne_fun hcont continuous_const, Metric.dense_iff.mpr fun y ε hε => ?_⟩
  by_cases hy : w ⬝ᵥ y ≠ r
  · exact ⟨y, Metric.mem_ball_self hε, hy⟩
  · push Not at hy
    set t : ℝ := ε / (2 * (‖w‖ + 1)) with ht_def
    have htpos : 0 < t := div_pos hε (by positivity)
    refine ⟨y + t • w, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos htpos]
      have hlt : t * ‖w‖ < ε := by
        rw [ht_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg w]
      exact hlt
    · show w ⬝ᵥ (y + t • w) ≠ r
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hy]
      have hww : 0 < w ⬝ᵥ w := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
        exact Finset.sum_pos' (fun j _ => mul_self_nonneg (w j))
          ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
      have hpos : 0 < t * (w ⬝ᵥ w) := mul_pos htpos hww
      linarith

/-- Finite intersection of open dense sets is open and dense. -/
private theorem isOpen_and_dense_biInter {α X : Type*} [TopologicalSpace X]
    (s : Finset α) (U : α → Set X) (hU : ∀ a ∈ s, IsOpen (U a) ∧ Dense (U a)) :
    IsOpen (⋂ a ∈ s, U a) ∧ Dense (⋂ a ∈ s, U a) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
      exact ⟨isOpen_univ, dense_univ⟩
  | insert a s ha ih =>
      simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left]
      obtain ⟨hoA, hdA⟩ := hU a (Finset.mem_insert_self a s)
      obtain ⟨hoB, hdB⟩ := ih fun b hb => hU b (Finset.mem_insert_of_mem hb)
      refine ⟨hoA.inter hoB, dense_iff_inter_open.mpr fun V hVo hVne => ?_⟩
      obtain ⟨x, hxV, hxA⟩ := hdA.inter_open_nonempty V hVo hVne
      obtain ⟨y, ⟨hyV, hyA⟩, hyB⟩ := hdB.inter_open_nonempty (V ∩ U a) (hVo.inter hoA) ⟨x, hxV, hxA⟩
      exact ⟨y, hyV, hyA, hyB⟩

/-- For a full-dimensional polytope `K ⊂ ℝᵐ` with `0 ∈ interior K` (`m ≥ 2`), any facet `F(K, u)`
contains a point outside any finite family of proper subspaces of `ℝᵐ`. -/
private theorem exists_mem_facet_not_mem_subspaces {m : ℕ} {K : Set (Fin m → ℝ)}
    (hK : IsPolytope K) (h0 : (0 : Fin m → ℝ) ∈ interior K) (hm : 2 ≤ m)
    {u : Fin m → ℝ} (hu : u ∈ facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m K)
    (𝒮 : Finset (Submodule ℝ (Fin m → ℝ))) (h𝒮 : ∀ S ∈ 𝒮, Module.finrank ℝ S < m) :
    ∃ x ∈ normalFace K u, ∀ S ∈ 𝒮, x ∉ S := by
  classical
  have hKfull : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin m → ℝ)) m K := by
    refine ⟨hK, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
    exact (interior_nonempty_iff_finrank_vectorSpan hK.isConvexBody.2.2 hK.isConvexBody.1).mp ⟨0, h0⟩
  have huinfo := (mem_facetNormals hKfull (by omega)).mp hu
  have hu0 : u ≠ 0 := facetNormals_ne_zero hKfull (by omega) hu
  have hF : IsFullPolytopeIn (facetSubspace ⊤ u) (m - 1) (normalFace K u) :=
    isFullPolytopeIn_facet hKfull (by omega) hu
  obtain ⟨x₀, hx₀F⟩ := hF.1.isConvexBody.1
  have hux₀ : 0 < u ⬝ᵥ x₀ := by
    rw [support_eq_of_mem_normalFace hx₀F]
    exact support_pos_of_mem_interior hK.isConvexBody.2.1 hK.isConvexBody.1 h0 hu0
  obtain ⟨f⟩ := exists_orthonormalFrame (facetSubspace (⊤ : Submodule ℝ (Fin m → ℝ)) u) hF.2.2
  -- Translating `F(K, u)` by `-x₀` places it inside `facetSubspace ⊤ u`, with nonempty interior in
  -- coordinates of `f`.
  set F0 : Set (Fin m → ℝ) := normalFace K u + {-x₀} with hF0_def
  have hF0_sub : F0 ⊆ (facetSubspace (⊤ : Submodule ℝ (Fin m → ℝ)) u : Set (Fin m → ℝ)) := by
    rintro _ ⟨x, hxF, _, rfl, rfl⟩
    refine ⟨Submodule.mem_top, ?_⟩
    show u ⬝ᵥ (x + -x₀) = 0
    rw [dotProduct_add, dotProduct_neg, dotProduct_eq_of_mem_normalFace hxF hx₀F]
    ring
  have hF0_full : IsFullPolytopeIn (facetSubspace ⊤ u) (m - 1) F0 := hF.add_singleton (-x₀)
  have hUint : (interior (f.coord '' F0)).Nonempty :=
    (f.interior_coord_nonempty_iff hF0_full.1.isConvexBody.2.2 hF0_full.1.isConvexBody.1
      hF0_full.2.1.le).mpr (by rw [hF0_full.2.1, hF0_full.2.2])
  -- For each proper subspace `S ∈ 𝒮`, pick an orthogonal nonzero vector `z_S`.
  have hchoose : ∀ S : Submodule ℝ (Fin m → ℝ),
      ∃ z : Fin m → ℝ, Module.finrank ℝ S < m → z ≠ 0 ∧ ∀ x ∈ S, z ⬝ᵥ x = 0 := by
    intro S
    by_cases h : Module.finrank ℝ S < m
    · obtain ⟨z, hz0, hzS⟩ := exists_orth_ne_zero_of_finrank_lt h
      exact ⟨z, fun _ => ⟨hz0, hzS⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose z hz using hchoose
  let G : Submodule ℝ (Fin m → ℝ) → Set (Fin (m - 1) → ℝ) :=
    fun S => {y | z S ⬝ᵥ (x₀ + f.embed y) ≠ 0}
  have hG : ∀ S ∈ 𝒮, IsOpen (G S) ∧ Dense (G S) := by
    intro S hS
    obtain ⟨hz0, _⟩ := hz S (h𝒮 S hS)
    have hdot : ∀ y : Fin (m - 1) → ℝ, z S ⬝ᵥ (x₀ + f.embed y) =
        z S ⬝ᵥ x₀ + f.coord (z S) ⬝ᵥ y := by
      intro y
      rw [dotProduct_add]
      congr 1
      rw [f.embed_apply, dotProduct_sum, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dotProduct_smul, smul_eq_mul, f.coord_apply, dotProduct_comm (f.vec i) (z S), mul_comm]
    by_cases hfz : f.coord (z S) = 0
    · -- `z S` is orthogonal to `ker u`; since `z S ≠ 0` and `u ⬝ᵥ x₀ > 0`, `z S ⬝ᵥ x₀ ≠ 0`.
      have hzx0 : z S ⬝ᵥ x₀ ≠ 0 := by
        intro hzero
        apply hz0
        have hall : ∀ v : Fin m → ℝ, z S ⬝ᵥ v = 0 := by
          intro v
          set c : ℝ := (u ⬝ᵥ v) / (u ⬝ᵥ x₀)
          set w : Fin m → ℝ := v - c • x₀
          have hwmem : w ∈ facetSubspace (⊤ : Submodule ℝ (Fin m → ℝ)) u := by
            refine ⟨Submodule.mem_top, ?_⟩
            show u ⬝ᵥ (v - c • x₀) = 0
            rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hux₀.ne', sub_self]
          have hzw : z S ⬝ᵥ w = 0 := by
            rw [← f.embed_coord hwmem]
            have h1 := hdot (f.coord w)
            rw [dotProduct_add, hzero, zero_add, hfz, zero_dotProduct, add_zero] at h1
            exact h1
          have hv : v = w + c • x₀ := by simp [w]
          rw [hv, dotProduct_add, dotProduct_smul, smul_eq_mul, hzw, hzero, mul_zero, add_zero]
        ext i
        have hi := hall (Pi.single i 1)
        simpa [dotProduct_single] using hi
      have hGuniv : G S = Set.univ := by
        ext y
        simp only [G, Set.mem_ofPred_eq, Set.mem_univ, iff_true, hdot, hfz, zero_dotProduct, add_zero]
        exact hzx0
      rw [hGuniv]
      exact ⟨isOpen_univ, dense_univ⟩
    · have hGeq : G S = {y : Fin (m - 1) → ℝ | f.coord (z S) ⬝ᵥ y ≠ -(z S ⬝ᵥ x₀)} := by
        ext y
        simp only [G, Set.mem_ofPred_eq, hdot]
        constructor <;> intro h h' <;> apply h <;> linarith
      rw [hGeq]
      exact isOpen_and_dense_dotProduct_ne hfz (-(z S ⬝ᵥ x₀))
  obtain ⟨_, hd⟩ := isOpen_and_dense_biInter 𝒮 G hG
  obtain ⟨y, hyU, hyG⟩ := hd.inter_open_nonempty _ isOpen_interior hUint
  obtain ⟨w, hwF0, hwy⟩ := interior_subset hyU
  obtain ⟨x, hxF, _, rfl, rfl⟩ := hwF0
  have hxmem : x + -x₀ ∈ facetSubspace (⊤ : Submodule ℝ (Fin m → ℝ)) u :=
    hF0_sub ⟨x, hxF, -x₀, rfl, rfl⟩
  have hxeq : x₀ + f.embed y = x := by
    rw [← hwy, f.embed_coord hxmem]
    ext i; simp
  refine ⟨x, hxF, fun S hS hxS => ?_⟩
  have h1 : y ∈ G S := Set.mem_iInter₂.mp hyG S hS
  rw [show G S = {y | z S ⬝ᵥ (x₀ + f.embed y) ≠ 0} from rfl, Set.mem_ofPred_eq, hxeq] at h1
  exact h1 ((hz S (h𝒮 S hS)).2 x hxS)

/-- For a compact convex set `K ⊂ ℝᵐ` with `0 ∈ interior K`, `gauge K x > 0` for all `x ≠ 0`. -/
private theorem gauge_pos_of_ne_zero {m : ℕ} {K : Set (Fin m → ℝ)} (hKc : IsCompact K)
    (h0 : (0 : Fin m → ℝ) ∈ interior K) {x : Fin m → ℝ} (hx : x ≠ 0) :
    0 < gauge K x := by
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.mp hKc.isBounded
  have h0K : (0 : Fin m → ℝ) ∈ K := interior_subset h0
  have hRnn : 0 ≤ R := by
    have := hR h0K h0K
    simpa using this
  have hR1 : 0 < R + 1 := by linarith
  have hnorm_le : ∀ y ∈ K, ‖y‖ ≤ R := fun y hy => by
    have := hR hy h0K
    simpa [dist_zero_right] using this
  have hne : ({t : ℝ | 0 < t ∧ x ∈ t • K}).Nonempty := by
    set t := 2 * ‖x‖ / r
    have htpos : 0 < t := div_pos (mul_pos two_pos (norm_pos_iff.mpr hx)) hrpos
    refine ⟨t, htpos, ?_⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ htpos.ne']
    apply interior_subset
    apply hrball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos)]
    have hcalc : t⁻¹ * ‖x‖ = r / 2 := by
      have hnx : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
      dsimp only [t]
      field_simp [hrpos.ne', hnx]
    rw [hcalc]
    linarith
  have hle : ‖x‖ / (R + 1) ≤ gauge K x := by
    rw [gauge]
    refine le_csInf hne fun t ht => ?_
    obtain ⟨y, hyK, rfl⟩ := ht.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, div_le_iff₀ hR1]
    nlinarith [hnorm_le y hyK, ht.1]
  exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hx) hR1) hle

/-- For a compact convex set `K ⊂ ℝᵐ` with `0 ∈ interior K`, `gauge K` is continuous. -/
private theorem continuous_gauge_of_mem_interior {m : ℕ} {K : Set (Fin m → ℝ)}
    (hKcvx : Convex ℝ K) (h0 : (0 : Fin m → ℝ) ∈ interior K) :
    Continuous (gauge K) := by
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  have habs : Absorbent ℝ K := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)
  have hle_norm : ∀ z : Fin m → ℝ, gauge K z ≤ (2 / r) * ‖z‖ := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp [gauge_zero]
    · set t := (2 / r) * ‖z‖
      have htpos : 0 < t := mul_pos (div_pos two_pos hrpos) (norm_pos_iff.mpr hz)
      have hmem : z ∈ t • K := by
        rw [Set.mem_smul_set_iff_inv_smul_mem₀ htpos.ne']
        apply interior_subset
        apply hrball
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr htpos)]
        have hcalc : t⁻¹ * ‖z‖ = r / 2 := by
          have hnz : ‖z‖ ≠ 0 := (norm_pos_iff.mpr hz).ne'
          dsimp only [t]
          field_simp [hrpos.ne', hnz]
        rw [hcalc]
        linarith
      exact gauge_le_of_mem htpos.le hmem
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε * r / 4, by positivity, fun y hy => ?_⟩
  have h1 : gauge K y ≤ gauge K x + gauge K (y - x) := by
    have := gauge_add_le hKcvx habs x (y - x)
    simpa [add_sub_cancel] using this
  have h2 : gauge K x ≤ gauge K y + gauge K (x - y) := by
    have := gauge_add_le hKcvx habs y (x - y)
    simpa [add_sub_cancel] using this
  rw [Real.dist_eq, abs_lt]
  have hd : ‖y - x‖ < ε * r / 4 := by simpa [dist_eq_norm] using hy
  have hd' : ‖x - y‖ < ε * r / 4 := by rw [norm_sub_rev]; exact hd
  have hb1 : gauge K (y - x) < ε := by
    have := hle_norm (y - x)
    have hmul : (2 / r) * ‖y - x‖ < (2 / r) * (ε * r / 4) :=
      mul_lt_mul_of_pos_left hd (div_pos two_pos hrpos)
    have heq : (2 / r) * (ε * r / 4) = ε / 2 := by field_simp [hrpos.ne']; ring
    linarith
  have hb2 : gauge K (x - y) < ε := by
    have := hle_norm (x - y)
    have hmul : (2 / r) * ‖x - y‖ < (2 / r) * (ε * r / 4) :=
      mul_lt_mul_of_pos_left hd' (div_pos two_pos hrpos)
    have heq : (2 / r) * (ε * r / 4) = ε / 2 := by field_simp [hrpos.ne']; ring
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Facet-graph connectivity in `ℝᵐ` (`m ≥ 2`) for a polytope `K` with `0 ∈ interior K`. -/
private theorem facetGraph_connected_top {m : ℕ} {K : Set (Fin m → ℝ)}
    (hK : IsPolytope K) (h0 : (0 : Fin m → ℝ) ∈ interior K) (hm : 2 ≤ m)
    {u_a u_b : Fin m → ℝ}
    (ha : u_a ∈ facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m K)
    (hb : u_b ∈ facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m K) :
    Relation.ReflTransGen (IsRidgePair (⊤ : Submodule ℝ (Fin m → ℝ)) m K) u_a u_b := by
  classical
  have hKfull : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin m → ℝ)) m K := by
    refine ⟨hK, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
    exact (interior_nonempty_iff_finrank_vectorSpan hK.isConvexBody.2.2 hK.isConvexBody.1).mp ⟨0, h0⟩
  have hK' := hK
  obtain ⟨A, hAfin, hAne, hKeq⟩ := hK'
  set Afin : Finset (Fin m → ℝ) := hAfin.toFinset with hAfin_def
  have hAcoe : (Afin : Set (Fin m → ℝ)) = A := hAfin.coe_toFinset
  -- Finite family of subspaces spanned by subsets of `A` of dimension `≤ m - 2`.
  set ℬ : Finset (Finset (Fin m → ℝ)) :=
    Afin.powerset.filter (fun B => Module.finrank ℝ (Submodule.span ℝ (B : Set (Fin m → ℝ))) ≤ m - 2)
  set 𝒮₁ : Finset (Submodule ℝ (Fin m → ℝ)) :=
    ℬ.image (fun B : Finset (Fin m → ℝ) => Submodule.span ℝ (B : Set (Fin m → ℝ)))
  have h𝒮₁ : ∀ S ∈ 𝒮₁, Module.finrank ℝ S < m := by
    intro S hS
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hS
    have hle := (Finset.mem_filter.mp hB).2
    omega
  -- Pick `p ∈ F(K, u_a)` avoiding every `span(B)` (`B ∈ ℬ`).
  obtain ⟨p, hpFa, hpAvoid⟩ := exists_mem_facet_not_mem_subspaces hK h0 hm ha 𝒮₁ h𝒮₁
  have hp0 : p ≠ 0 := by
    intro h
    subst h
    have hu0 := facetNormals_ne_zero hKfull (by omega) ha
    have hpos := support_pos_of_mem_interior hK.isConvexBody.2.1 hK.isConvexBody.1 h0 hu0
    have heq := support_eq_of_mem_normalFace hpFa
    rw [dotProduct_zero] at heq
    linarith
  -- Pick `q ∈ F(K, u_b)` avoiding `span {p}` and every `span (insert p B)` (`B ∈ ℬ`).
  set Lp : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ ({p} : Set (Fin m → ℝ))
  set 𝒮₂ : Finset (Submodule ℝ (Fin m → ℝ)) :=
    insert Lp (ℬ.image (fun B : Finset (Fin m → ℝ) =>
      Submodule.span ℝ (insert p (B : Set (Fin m → ℝ)))))
  have h𝒮₂ : ∀ S ∈ 𝒮₂, Module.finrank ℝ S < m := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS'
    · have h1 : Module.finrank ℝ Lp ≤ 1 := by
        simpa [Lp] using finrank_span_le_card ({p} : Set (Fin m → ℝ))
      omega
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hS'
      have hBle := (Finset.mem_filter.mp hB).2
      have hsup : Submodule.span ℝ (insert p (B : Set (Fin m → ℝ))) =
          Lp ⊔ Submodule.span ℝ (B : Set (Fin m → ℝ)) := by
        rw [Set.insert_eq, Submodule.span_union]
      rw [hsup]
      have hle := Submodule.finrank_sup_add_finrank_inf_eq Lp
        (Submodule.span ℝ (B : Set (Fin m → ℝ)))
      have hLp1 : Module.finrank ℝ Lp ≤ 1 := by
        simpa [Lp] using finrank_span_le_card ({p} : Set (Fin m → ℝ))
      omega
  obtain ⟨q, hqFb, hqAvoid⟩ := exists_mem_facet_not_mem_subspaces hK h0 hm hb 𝒮₂ h𝒮₂
  have hqLp : q ∉ Lp := hqAvoid Lp (Finset.mem_insert_self _ _)
  -- The 2-plane `span {p, q}` avoids every `span(B)` (`B ∈ ℬ`) except at `0`, and `(1-t)p + t q ≠ 0`.
  have hline_ne : ∀ t : ℝ, (1 - t) • p + t • q ≠ 0 := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp [hp0] at ht
    · apply hqLp
      have hqeq : q = (-(t⁻¹ * (1 - t))) • p := by
        have h1 : t • q = -((1 - t) • p) := eq_neg_of_add_eq_zero_right ht
        have h2 : (t⁻¹ * t) • q = t⁻¹ • (-((1 - t) • p)) := by rw [← h1, smul_smul]
        rw [inv_mul_cancel₀ ht0, one_smul, smul_neg, smul_smul, ← neg_smul] at h2
        exact h2
      rw [hqeq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton p))
  have hplane_avoid : ∀ t : ℝ, ∀ B ∈ ℬ, ∀ c : ℝ, c ≠ 0 →
      c • ((1 - t) • p + t • q) ∉ Submodule.span ℝ (B : Set (Fin m → ℝ)) := by
    intro t B hB c hc hmem
    have hmem' : (1 - t) • p + t • q ∈ Submodule.span ℝ (B : Set (Fin m → ℝ)) := by
      have := Submodule.smul_mem _ c⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    by_cases ht0 : t = 0
    · subst ht0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at hmem'
      exact hpAvoid _ (Finset.mem_image_of_mem _ hB) hmem'
    · apply hqAvoid (Submodule.span ℝ (insert p (B : Set (Fin m → ℝ))))
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hB))
      have h1 : t • q = ((1 - t) • p + t • q) - (1 - t) • p := (add_sub_cancel_left _ _).symm
      have h2 : t • q ∈ Submodule.span ℝ (insert p (B : Set (Fin m → ℝ))) := by
        rw [h1]
        exact Submodule.sub_mem _
          (Submodule.span_mono (Set.subset_insert p _) hmem')
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert p _)))
      have h3 := Submodule.smul_mem _ t⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at h3
  -- Define the radial boundary path `γ(t) = ((1-t)p + t q) / gauge K ((1-t)p + t q)`.
  let v : ℝ → Fin m → ℝ := fun t => (1 - t) • p + t • q
  let γ : ℝ → Fin m → ℝ := fun t => (gauge K (v t))⁻¹ • v t
  have hgpos : ∀ t : ℝ, 0 < gauge K (v t) := fun t =>
    gauge_pos_of_ne_zero hK.isConvexBody.2.1 h0 (hline_ne t)
  have hγ_cont : Continuous γ := by
    have hv_cont : Continuous v := by
      unfold v; fun_prop
    exact ((continuous_gauge_of_mem_interior hK.isConvexBody.2.2 h0).comp hv_cont |>.inv₀
      (fun t => (hgpos t).ne')).smul hv_cont
  have hγ_gauge : ∀ t : ℝ, gauge K (γ t) = 1 := by
    intro t
    dsimp only [γ]
    rw [gauge_smul_of_nonneg (inv_pos.mpr (hgpos t)).le (v t), smul_eq_mul,
      inv_mul_cancel₀ (hgpos t).ne']
  have hγ_fr : ∀ t : ℝ, γ t ∈ frontier K := fun t =>
    (gauge_eq_one_iff_mem_frontier hK.isConvexBody.2.2 (mem_interior_iff_mem_nhds.mp h0)).mp
      (hγ_gauge t)
  have hγ_K : ∀ t : ℝ, γ t ∈ K := fun t =>
    hK.isConvexBody.2.1.isClosed.closure_eq ▸ (hγ_fr t).1
  have hγ_notint : ∀ t : ℝ, γ t ∉ interior K := fun t => (hγ_fr t).2
  have hγ_0 : γ 0 = p := by
    have hp_notint : p ∉ interior K := by
      intro hpint
      have hu0 := facetNormals_ne_zero hKfull (by omega) ha
      have hpos := support_pos_of_mem_interior (hK.add_singleton (-p)).isConvexBody.2.1
        (hK.add_singleton (-p)).isConvexBody.1 (zero_mem_interior_add_singleton hpint) hu0
      rw [support_add_singleton hK.isConvexBody.2.1 hK.isConvexBody.1,
        dotProduct_neg, support_eq_of_mem_normalFace hpFa] at hpos
      linarith
    have hgp : gauge K p = 1 :=
      (gauge_eq_one_iff_mem_frontier hK.isConvexBody.2.2 (mem_interior_iff_mem_nhds.mp h0)).mpr
        ⟨subset_closure ((normalFace_subset K u_a) hpFa), hp_notint⟩
    simp [γ, v, hgp]
  have hγ_1 : γ 1 = q := by
    have hq_notint : q ∉ interior K := by
      intro hqint
      have hu0 := facetNormals_ne_zero hKfull (by omega) hb
      have hpos := support_pos_of_mem_interior (hK.add_singleton (-q)).isConvexBody.2.1
        (hK.add_singleton (-q)).isConvexBody.1 (zero_mem_interior_add_singleton hqint) hu0
      rw [support_add_singleton hK.isConvexBody.2.1 hK.isConvexBody.1,
        dotProduct_neg, support_eq_of_mem_normalFace hqFb] at hpos
      linarith
    have hgq : gauge K q = 1 :=
      (gauge_eq_one_iff_mem_frontier hK.isConvexBody.2.2 (mem_interior_iff_mem_nhds.mp h0)).mpr
        ⟨subset_closure ((normalFace_subset K u_b) hqFb), hq_notint⟩
    simp [γ, v, hgq]
  -- Every `γ(t)` lies in some facet of `K`.
  have hγ_fac : ∀ t : ℝ, ∃ u ∈ facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m K,
      γ t ∈ normalFace K u := by
    intro t
    have hnot : ¬MemRelInt (⊤ : Submodule ℝ (Fin m → ℝ)) hKfull.2.2 K (γ t) := by
      rw [memRelInt_iff_of_frame hKfull.2.2 (OrthonormalFrame.std m)]
      have himg : (OrthonormalFrame.std m).coord '' K = K := by
        ext z; simp [OrthonormalFrame.std_coord]
      rw [himg, OrthonormalFrame.std_coord]
      exact hγ_notint t
    exact exists_mem_facet_of_not_memRelInt hKfull (by omega) (hγ_K t) hnot
  -- Any two distinct facets meeting at `γ(t)` form a ridge pair.
  have hγ_ridge : ∀ t : ℝ, ∀ u ∈ facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m K,
      ∀ w ∈ facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m K,
      u ≠ w → γ t ∈ normalFace K u → γ t ∈ normalFace K w →
      IsRidgePair (⊤ : Submodule ℝ (Fin m → ℝ)) m K u w := by
    intro t u hu w hw huw hgu hgw
    have huinfo := (mem_facetNormals hKfull (by omega)).mp hu
    have hwinfo := (mem_facetNormals hKfull (by omega)).mp hw
    have hu0 := facetNormals_ne_zero hKfull (by omega) hu
    have hw0 := facetNormals_ne_zero hKfull (by omega) hw
    have hne_neg : w ≠ -u := by
      intro hneg
      subst hneg
      have h1 : u ⬝ᵥ γ t = support K u := support_eq_of_mem_normalFace hgu
      have h2 : (-u) ⬝ᵥ γ t = support K (-u) := support_eq_of_mem_normalFace hgw
      have hp1 := support_pos_of_mem_interior hK.isConvexBody.2.1 hK.isConvexBody.1 h0 hu0
      have hp2 := support_pos_of_mem_interior hK.isConvexBody.2.1 hK.isConvexBody.1 h0 (neg_ne_zero.mpr hu0)
      rw [neg_dotProduct] at h2
      linarith
    set E : Set (Fin m → ℝ) := normalFace K u ∩ normalFace K w with hE_def
    have hEne : E.Nonempty := ⟨γ t, hgu, hgw⟩
    -- Upper bound: `vectorSpan E ≤ ridgeSubspace ⊤ u w`, which has dimension `m - 2`.
    have hE_le_ridge : vectorSpan ℝ E ≤ ridgeSubspace ⊤ u w := by
      refine le_inf (le_inf le_top ?_) ?_
      · intro x hx
        rw [LinearMap.mem_ker]
        exact dotProduct_eq_zero_of_mem_vectorSpan
          (fun y hy => support_eq_of_mem_normalFace hy.1) x hx
      · intro x hx
        rw [LinearMap.mem_ker]
        exact dotProduct_eq_zero_of_mem_vectorSpan
          (fun y hy => support_eq_of_mem_normalFace hy.2) x hx
    have hridge_dim : Module.finrank ℝ (ridgeSubspace (⊤ : Submodule ℝ (Fin m → ℝ)) u w) = m - 2 := by
      rw [← facetSubspace_ridgeNormal huinfo.2.1 hwinfo.2.1 (Ne.symm huw) hne_neg]
      have h1 : Module.finrank ℝ (facetSubspace (⊤ : Submodule ℝ (Fin m → ℝ)) u) = m - 1 :=
        (isFullPolytopeIn_facet hKfull (by omega) hu).2.2
      have hrmem : ridgeNormal u w ∈ facetSubspace (⊤ : Submodule ℝ (Fin m → ℝ)) u :=
        ridgeNormal_mem_facetSubspace huinfo.1 hwinfo.1 huinfo.2.1
      have hr0 : ridgeNormal u w ≠ 0 := by
        intro h0'
        have hdot := ridgeNormal_dot_self huinfo.2.1 hwinfo.2.1 (Ne.symm huw) hne_neg
        rw [h0', dotProduct_zero] at hdot
        norm_num at hdot
      rw [facetSubspace_finrank h1 hrmem hr0]
      omega
    have hE_le : Module.finrank ℝ (vectorSpan ℝ E) ≤ m - 2 := by
      calc Module.finrank ℝ (vectorSpan ℝ E)
          ≤ Module.finrank ℝ (ridgeSubspace (⊤ : Submodule ℝ (Fin m → ℝ)) u w) :=
            Submodule.finrank_mono hE_le_ridge
        _ = m - 2 := hridge_dim
    -- Lower bound: `finrank (vectorSpan E) < m - 2` would put `γ(t)` into `span(B)` for some `B ∈ ℬ`.
    have hE_ge : m - 2 ≤ Module.finrank ℝ (vectorSpan ℝ E) := by
      by_contra hlt
      push Not at hlt
      have hEface : E = normalFace K (u + w) := (normalFace_add_eq_inter hgu hgw).symm
      have hEconv : E = convexHull ℝ (normalFace A (u + w)) := by
        rw [hEface, hKeq]
        exact normalFace_convexHull hAfin (u + w)
      have hBfin : (normalFace A (u + w)).Finite := hAfin.subset (normalFace_subset A (u + w))
      set B : Finset (Fin m → ℝ) := hBfin.toFinset
      have hBsub : B ⊆ Afin := by
        intro x hx
        rw [hAfin_def, Set.Finite.mem_toFinset]
        exact (normalFace_subset A (u + w)) (hBfin.mem_toFinset.mp hx)
      have hBcoe : (B : Set (Fin m → ℝ)) = normalFace A (u + w) := hBfin.coe_toFinset
      have hB_span_le : Submodule.span ℝ (B : Set (Fin m → ℝ)) ≤
          Submodule.span ℝ ({γ t} : Set (Fin m → ℝ)) ⊔ vectorSpan ℝ E := by
        rw [Submodule.span_le]
        intro x hxB
        have hxE : x ∈ E := by
          rw [hEconv]
          exact subset_convexHull ℝ _ (hBcoe ▸ hxB)
        have hdecomp : x = γ t + (x - γ t) := (add_sub_cancel _ _).symm
        rw [hdecomp]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _)))
          (Submodule.mem_sup_right (vsub_mem_vectorSpan ℝ hxE ⟨hgu, hgw⟩))
      have hBdim : Module.finrank ℝ (Submodule.span ℝ (B : Set (Fin m → ℝ))) ≤ m - 2 := by
        have h1 := Submodule.finrank_mono hB_span_le
        have h2 := Submodule.finrank_sup_add_finrank_inf_eq
          (Submodule.span ℝ ({γ t} : Set (Fin m → ℝ))) (vectorSpan ℝ E)
        have h3 : Module.finrank ℝ (Submodule.span ℝ ({γ t} : Set (Fin m → ℝ))) ≤ 1 := by
          simpa using finrank_span_le_card ({γ t} : Set (Fin m → ℝ))
        omega
      have hBmem : B ∈ ℬ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBsub, hBdim⟩
      have hγinB : γ t ∈ Submodule.span ℝ (B : Set (Fin m → ℝ)) := by
        have h1 : γ t ∈ convexHull ℝ (B : Set (Fin m → ℝ)) := by
          rw [hBcoe, ← hEconv]; exact ⟨hgu, hgw⟩
        exact convexHull_min (fun x hx => Submodule.subset_span hx)
          (Submodule.span ℝ (B : Set (Fin m → ℝ))).convex h1
      exact hplane_avoid t B hBmem (gauge K (v t))⁻¹ (inv_pos.mpr (hgpos t)).ne' hγinB
    exact ⟨hu, hw, hEne, le_antisymm hE_le hE_ge⟩
  -- Connectedness of `[0, 1]` transfers membership in the ridge-component `C` from `0` to `1`.
  set F := facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m K
  set C : Finset (Fin m → ℝ) :=
    F.filter (fun u => Relation.ReflTransGen (IsRidgePair (⊤ : Submodule ℝ (Fin m → ℝ)) m K) u_a u)
  set X : Set ℝ := ⋃ u ∈ C, γ ⁻¹' normalFace K u
  set Y : Set ℝ := ⋃ u ∈ F \ C, γ ⁻¹' normalFace K u
  have hXclosed : IsClosed X :=
    C.finite_toSet.isClosed_biUnion fun u _ =>
      (isCompact_normalFace hK.isConvexBody.2.1 u).isClosed.preimage hγ_cont
  have hYclosed : IsClosed Y :=
    (F \ C).finite_toSet.isClosed_biUnion fun u _ =>
      (isCompact_normalFace hK.isConvexBody.2.1 u).isClosed.preimage hγ_cont
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ X ∪ Y := by
    intro t _
    obtain ⟨u, huF, hgu⟩ := hγ_fac t
    by_cases huC : u ∈ C
    · exact Or.inl (Set.mem_biUnion huC hgu)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨huF, huC⟩) hgu)
  have hdisj : Disjoint X Y := by
    rw [Set.disjoint_left]
    intro t htX htY
    obtain ⟨u, huC, hgu⟩ := Set.mem_iUnion₂.mp htX
    obtain ⟨w, hwFC, hgw⟩ := Set.mem_iUnion₂.mp htY
    have huF : u ∈ F := (Finset.mem_filter.mp huC).1
    have huReach : Relation.ReflTransGen (IsRidgePair ⊤ m K) u_a u := (Finset.mem_filter.mp huC).2
    have hwF : w ∈ F := (Finset.mem_sdiff.mp hwFC).1
    have hwNotC : w ∉ C := (Finset.mem_sdiff.mp hwFC).2
    have huw : u ≠ w := fun heq => hwNotC (heq ▸ huC)
    have hridge := hγ_ridge t u huF w hwF huw hgu hgw
    exact hwNotC (Finset.mem_filter.mpr ⟨hwF, huReach.tail hridge⟩)
  have h0X : (0 : ℝ) ∈ X := by
    have haC : u_a ∈ C := Finset.mem_filter.mpr ⟨ha, Relation.ReflTransGen.refl⟩
    refine Set.mem_biUnion haC ?_
    show γ 0 ∈ normalFace K u_a
    rw [hγ_0]
    exact hpFa
  have hIccX : Set.Icc (0 : ℝ) 1 ⊆ X := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨t₁, ht₁Icc, ht₁notX⟩ := hnot
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ Yᶜ ∪ Xᶜ := fun t _ => by
      by_cases htY : t ∈ Y
      · exact Or.inr fun htX => Set.disjoint_left.mp hdisj htX htY
      · exact Or.inl htY
    have hne1 : (Set.Icc (0 : ℝ) 1 ∩ Yᶜ).Nonempty :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, fun h0Y => Set.disjoint_left.mp hdisj h0X h0Y⟩
    have hne2 : (Set.Icc (0 : ℝ) 1 ∩ Xᶜ).Nonempty := ⟨t₁, ht₁Icc, ht₁notX⟩
    obtain ⟨t, htIcc, htnotY, htnotX⟩ :=
      isPreconnected_Icc Yᶜ Xᶜ hYclosed.isOpen_compl hXclosed.isOpen_compl hsub hne1 hne2
    rcases hcov htIcc with htX | htY
    · exact htnotX htX
    · exact htnotY htY
  have h1X : (1 : ℝ) ∈ X := hIccX ⟨zero_le_one, le_rfl⟩
  obtain ⟨u, huC, h1u⟩ := Set.mem_iUnion₂.mp h1X
  have huF : u ∈ F := (Finset.mem_filter.mp huC).1
  have huReach : Relation.ReflTransGen (IsRidgePair ⊤ m K) u_a u := (Finset.mem_filter.mp huC).2
  have h1b : γ 1 ∈ normalFace K u_b := by rw [hγ_1]; exact hqFb
  by_cases hub : u = u_b
  · exact hub ▸ huReach
  · exact huReach.tail (hγ_ridge 1 u huF u_b hb hub h1u h1b)

/-- **Facet-graph connectivity (ingredient of [CP22, Lemma 6.12])**: for any `m`-dimensional
polytope `P` in `W` (`m ≥ 2`), any two facet normals of `P` are connected by a chain of ridge
pairs. -/
theorem facetGraph_connected {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsFullPolytopeIn W m P) (hm : 2 ≤ m) {u v : Fin n → ℝ}
    (hu : u ∈ facetNormals W m P) (hv : v ∈ facetNormals W m P) :
    Relation.ReflTransGen (IsRidgePair W m P) u v := by
  -- Translate `P` so `0 ∈ relint_W(P)`, then transport via an orthonormal frame `f` of `W`.
  obtain ⟨p, hpP, hpint⟩ := exists_memRelInt hP
  set Q : Set (Fin n → ℝ) := P + {-p} with hQ_def
  have hQ : IsFullPolytopeIn W m Q := hP.add_singleton (-p)
  have h0Q : (0 : Fin n → ℝ) ∈ Q := ⟨p, hpP, -p, rfl, add_neg_cancel p⟩
  have h0Qint : MemRelInt W hQ.2.2 Q 0 := by
    simpa [hQ_def] using memRelInt_add_singleton hP.2.2 hpint
  obtain ⟨f⟩ := exists_orthonormalFrame W hQ.2.2
  set K : Set (Fin m → ℝ) := f.coord '' Q with hK_def
  have hKpoly : IsPolytope K := hQ.1.image f.coord
  have hK0 : (0 : Fin m → ℝ) ∈ interior K := by
    simpa [map_zero] using (memRelInt_iff_of_frame hQ.2.2 f).mp h0Qint
  have hKfull : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin m → ℝ)) m K := by
    refine ⟨hKpoly, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
    exact (interior_nonempty_iff_finrank_vectorSpan hKpoly.isConvexBody.2.2 hKpoly.isConvexBody.1).mp
      ⟨0, hK0⟩
  have hQsubW : Q ⊆ (W : Set (Fin n → ℝ)) := fun x hx => by
    have h := vsub_mem_vectorSpan ℝ hx h0Q
    rwa [vsub_eq_sub, sub_zero, hQ.2.1] at h
  -- `f.coord` sends facet normals of `P` to facet normals of `K`, and `f.embed` pulls ridge pairs
  -- of `K` back to ridge pairs of `P`.
  have hcoord_fac : ∀ w ∈ facetNormals W m P,
      f.coord w ∈ facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m K := by
    intro w hwP
    have hwQ : w ∈ facetNormals W m Q := by
      rwa [hQ_def, facetNormals_add_singleton hP (by omega) (-p)]
    have hwinfo := (mem_facetNormals hQ (by omega)).mp hwQ
    rw [mem_facetNormals hKfull (by omega)]
    refine ⟨Submodule.mem_top, ?_, ?_⟩
    · rw [f.dot_coord hwinfo.1 w]; exact hwinfo.2.1
    · rw [hK_def, f.normalFace_coord hwinfo.1 Q,
        f.finrank_vectorSpan_coord ((vectorSpan_subset (normalFace_subset Q w)).trans hQ.2.1.le)]
      exact hwinfo.2.2
  have hembed_fac : ∀ z ∈ facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m K,
      f.embed z ∈ facetNormals W m P := by
    intro z hzK
    have hzinfo := (mem_facetNormals hKfull (by omega)).mp hzK
    have hzQ : f.embed z ∈ facetNormals W m Q := by
      rw [mem_facetNormals hQ (by omega)]
      refine ⟨f.embed_mem z, ?_, ?_⟩
      · rw [f.dot_embed]; exact hzinfo.2.1
      · have h1 := f.finrank_vectorSpan_coord
          ((vectorSpan_subset (normalFace_subset Q (f.embed z))).trans hQ.2.1.le)
        rw [← f.normalFace_coord (f.embed_mem z) Q, f.coord_embed, ← hK_def, hzinfo.2.2] at h1
        exact h1.symm
    rwa [hQ_def, facetNormals_add_singleton hP (by omega) (-p)] at hzQ
  have hembed_ridge : ∀ {z₁ z₂ : Fin m → ℝ},
      IsRidgePair (⊤ : Submodule ℝ (Fin m → ℝ)) m K z₁ z₂ →
      IsRidgePair W m P (f.embed z₁) (f.embed z₂) := by
    intro z₁ z₂ hz
    have h1P : f.embed z₁ ∈ facetNormals W m P := hembed_fac z₁ hz.1
    have h2P : f.embed z₂ ∈ facetNormals W m P := hembed_fac z₂ hz.2.1
    have hinter_img : f.coord '' (normalFace Q (f.embed z₁) ∩ normalFace Q (f.embed z₂)) =
        normalFace K z₁ ∩ normalFace K z₂ := by
      have h1 : f.coord '' normalFace Q (f.embed z₁) = normalFace K z₁ := by
        rw [← f.normalFace_coord (f.embed_mem z₁) Q, f.coord_embed]
      have h2 : f.coord '' normalFace Q (f.embed z₂) = normalFace K z₂ := by
        rw [← f.normalFace_coord (f.embed_mem z₂) Q, f.coord_embed]
      rw [← h1, ← h2]
      exact Set.image_inter_on fun x hx y hy hxy =>
        f.coord_injOn (hQsubW ((normalFace_subset Q _) hx)) (hQsubW ((normalFace_subset Q _) hy)) hxy
    have hinterQ : normalFace Q (f.embed z₁) ∩ normalFace Q (f.embed z₂) =
        (normalFace P (f.embed z₁) ∩ normalFace P (f.embed z₂)) + {-p} := by
      ext y
      simp only [hQ_def, Set.mem_inter_iff, normalFace_add_singleton, Set.mem_add,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨x₁, hx₁, _, rfl, rfl⟩, ⟨x₂, hx₂, _, rfl, heq⟩⟩
        have hx12 : x₂ = x₁ := add_right_cancel heq
        exact ⟨x₁, ⟨hx₁, hx12 ▸ hx₂⟩, -p, rfl, rfl⟩
      · rintro ⟨x, ⟨hx₁, hx₂⟩, _, rfl, rfl⟩
        exact ⟨⟨x, hx₁, -p, rfl, rfl⟩, ⟨x, hx₂, -p, rfl, rfl⟩⟩
    have hneQ : (normalFace Q (f.embed z₁) ∩ normalFace Q (f.embed z₂)).Nonempty := by
      obtain ⟨y, hy⟩ := hz.2.2.1
      rw [← hinter_img] at hy
      obtain ⟨x, hx, -⟩ := hy
      exact ⟨x, hx⟩
    have hneP : (normalFace P (f.embed z₁) ∩ normalFace P (f.embed z₂)).Nonempty := by
      obtain ⟨y, hy⟩ := hneQ
      rw [hinterQ] at hy
      obtain ⟨x, hx, _, rfl, rfl⟩ := hy
      exact ⟨x, hx⟩
    have hdimQ : Module.finrank ℝ
        (vectorSpan ℝ (normalFace Q (f.embed z₁) ∩ normalFace Q (f.embed z₂))) = m - 2 := by
      have hsub : vectorSpan ℝ (normalFace Q (f.embed z₁) ∩ normalFace Q (f.embed z₂)) ≤ W :=
        (vectorSpan_subset (Set.inter_subset_left.trans (normalFace_subset Q _))).trans hQ.2.1.le
      have h1 := f.finrank_vectorSpan_coord hsub
      rw [hinter_img, hz.2.2.2] at h1
      exact h1.symm
    have hdimP : Module.finrank ℝ
        (vectorSpan ℝ (normalFace P (f.embed z₁) ∩ normalFace P (f.embed z₂))) = m - 2 := by
      have hvseq : vectorSpan ℝ ((normalFace P (f.embed z₁) ∩ normalFace P (f.embed z₂)) + {-p}) =
          vectorSpan ℝ (normalFace P (f.embed z₁) ∩ normalFace P (f.embed z₂)) := by
        have htr : (normalFace P (f.embed z₁) ∩ normalFace P (f.embed z₂)) + {-p} =
            (AffineEquiv.vaddConst ℝ (-p) : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) ''
              (normalFace P (f.embed z₁) ∩ normalFace P (f.embed z₂)) := by
          ext y
          simp only [Set.mem_add, Set.mem_singleton_iff, Set.mem_image,
            AffineEquiv.coe_toAffineMap, AffineEquiv.vaddConst_apply, vadd_eq_add]
          constructor
          · rintro ⟨x, hx, _, rfl, rfl⟩; exact ⟨x, hx, rfl⟩
          · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, -p, rfl, rfl⟩
        rw [htr, ← AffineMap.map_vectorSpan]
        simp
      rw [hinterQ, hvseq] at hdimQ
      exact hdimQ
    exact ⟨h1P, h2P, hneP, hdimP⟩
  have hpath := facetGraph_connected_top hKpoly hK0 hm (hcoord_fac u hu) (hcoord_fac v hv)
  have hlift : ∀ {z₁ z₂ : Fin m → ℝ},
      Relation.ReflTransGen (IsRidgePair (⊤ : Submodule ℝ (Fin m → ℝ)) m K) z₁ z₂ →
      Relation.ReflTransGen (IsRidgePair W m P) (f.embed z₁) (f.embed z₂) := by
    intro z₁ z₂ h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (hembed_ridge hstep)
  have huW : u ∈ W := ((mem_facetNormals hP (by omega)).mp hu).1
  have hvW : v ∈ W := ((mem_facetNormals hP (by omega)).mp hv).1
  simpa [f.embed_coord huW, f.embed_coord hvW] using hlift hpath

end FacetConnectivity

end PosetSharedMiddle
