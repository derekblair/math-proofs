import MathProofs.PosetSharedMiddle.ACPP.MixedVolume
import MathProofs.PosetSharedMiddle.ACPP.Faces
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Ridges: the support of a facet toward a ridge, and the second facet of a ridge

The mixed volume matrix of [CP22, §6.3] has one row for each facet of a polytope, and its entries
are mixed volumes of the ridges, the faces of dimension `m − 2` that two facets share, weighted by
the cotangents and cosecants of the angles between the facet normals. Two facts of [CP22, §6.2]
relate the support vector of a polytope to the support vectors of its facets: [CP22, Lemma 6.6],
which expresses the support of a facet toward a ridge through the support of the polytope, and
the identification of the ridges with the facets of the facets, which the proof of [CP22,
Lemma 6.8] uses when it applies the induction hypothesis to the facets. This file proves them.

* `support_normalFace_sub_smul` ([CP22, (6.3)]): `h_{F(K,u)}(v − c u) = h_{F(K,u)}(v) − c h_K(u)`
  for every `c`, because `⟨u, ·⟩` equals `h_K(u)` on the face.
* `support_normalFace_eq_of_mem` ([CP22, (6.4)]): if `F(K, u)` meets `F(K, v)`, then
  `h_{F(K,u)}(v) = h_K(v)`: the support of `K` in the direction of a neighboring facet is
  attained on the shared face. `support_normalFace_sub_smul_of_mem` is Lemma 6.6, the two
  together. `support_image_removeNth` is the support of a projected face.
* `normalFace_normalFace_eq_inter`: if `x ∈ F(K, u) ∩ F(K, v)`, then the face of `F(K, u)` in
  direction `v` is `F(K, u) ∩ F(K, v)`, and it is the face `F(K, u + v)` of `K`
  (`normalFace_add_eq_inter`).
* `exists_second_facet`: a facet of a facet of a polytope with nonempty interior lies in a
  second facet, which it meets in exactly that face. So the `(m − 2)`-faces of a polytope are
  the faces that two facets share, the pairs `(i, j) ∈ J` of [CP22, §6.3], and the facets of a
  facet `F⟨i⟩` are the ridges `F⟨ij⟩`: this is what identifies the facets of `F⟨i⟩` with the
  ridges when the induction hypothesis of [CP22, Lemma 6.8] is applied to the facets.
  `normalFace_normalFace_eq_of_subset`: a face of `K` contained in a facet is a face of the
  facet.
* `finrank_vectorSpan_le_of_hyperplane`: a set in a hyperplane has an affine hull of dimension at
  most `n − 1`; `vectorSpan_mono`, `vectorSpan_le`: the affine hull is monotone.
* `mixedVolume_image`: a linear isomorphism multiplies the mixed volumes by the absolute value of
  its determinant. `mixedVolume_comp_smul_volume`: two linear identifications of a subspace with
  `ℝᵐ` change the mixed volumes and the volumes by the same factor. So the mixed volumes of the
  projected facets and ridges, divided by the volumes of their projections, do not depend on the
  projection: the facet recursion of `MixedVolumeRecursion.lean` can be iterated.

The mixed volume matrix itself is not formalized, and nothing here is applied to the
Alexandrov–Fenchel inequality.

## Sources

[CP22] S. H. Chan, I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1, §6.2:
"Now let `m ≥ 2`, let `P ∈ A` be a simple polytope, and and let `J = J(A)` be given by
`J := {(i, j) ∈ [d]²` s.t. `dim F⟨ij⟩ = m − 2}`." "**Lemma 6.6** (cf. [Sch14, Eq. (5.4)]). Let
`m ≥ 2`, let `P ∈ A` be an `m`-dimensional polytope. Then, for all `(i, j) ∈ J`,
`(h_{F⟨i⟩})_j = (h_P)_j csc θ⟨ij⟩ − (h_P)_i cot θ⟨ij⟩`." Its proof: "Let `u⟨ij⟩ ⊥ u⟨i⟩` be the unit
normal vector of the `(m − 1)`-polytope `F⟨i⟩` at its `(m − 2)`-face `F⟨ij⟩`. Note that
`u⟨j⟩ = u⟨i⟩ cos θ⟨ij⟩ + u⟨ij⟩ sin θ⟨ij⟩`. This implies that `(h_{F⟨i⟩})_j = sup_{x∈F⟨i⟩} ⟨u⟨ij⟩, x⟩ =
sup_{x∈F⟨i⟩} ⟨u⟨j⟩, x⟩ csc θ⟨ij⟩ − ⟨u⟨i⟩, x⟩ cot θ⟨ij⟩`. On the other hand, we have
`sup_{x∈F⟨i⟩} ⟨u⟨j⟩, x⟩ = (h_P)_j` and `⟨u⟨i⟩, x⟩ = (h_P)_i` for all `x ∈ F⟨i⟩`, where the first
equality hold because we have `F⟨i⟩ ∩ F⟨j⟩ ≠ ∅` by the assumption that `(i, j) ∈ J`." And from
the proof of Lemma 6.8: "By the induction hypothesis, we have: `U(P₁, P₂, P₃, …, P_m) =
(1/m) ∑_{i=1}^d h₁(i) V(F₂^{⟨i⟩}, …, F_m^{⟨i⟩}) = (1/(m(m−1))) ∑_{i=1}^d ∑_{(i,j)∈J} h₁(i)
h_{F₂^{⟨i⟩}}(j) V(F₃^{⟨ij⟩}, …, F_m^{⟨ij⟩})`", the sum over the ridges `F⟨ij⟩` of the facet
`F⟨i⟩`.

In Lean the two equalities (6.3) and (6.4) are proved separately and for every real `c` in place
of `cot θ⟨ij⟩ / csc θ⟨ij⟩`: the direction `u⟨j⟩ − c u⟨i⟩` is any direction that agrees with
`u⟨j⟩` on the hyperplane of the facet up to a multiple of its normal. [CP22] states them for
unit normals and for the unit normal `u⟨ij⟩` of the ridge; the factor `sin θ⟨ij⟩` by which they
differ is not needed here. `exists_second_facet` is the fact, implicit in the index set `J` and
in the sum of (6.8), that the `(m − 2)`-dimensional faces are shared by two facets and are the
facets of the facets; [CP22] takes the structure of the faces of a polytope in an a-type as
known. It is proved for any polytope with nonempty interior, without simplicity: the second
facet is `F(K, v + τ u)` for the largest `τ` for which the generators of `K` off `F(K, u)` stay
below the supporting hyperplane of `F(K, u)` in direction `v + τ u`. The uniqueness of the
second facet, which simplicity expresses, is not proved.

[Sch14] R. Schneider, *Convex bodies: the Brunn–Minkowski theory*, 2nd ed., Cambridge University
Press, 2014 (cited by [CP22]; not consulted).
-/

namespace PosetSharedMiddle

open MeasureTheory Set
open scoped Pointwise

variable {ι : Type*} [Fintype ι]

/-! ### The support of a face -/

/-- The support is monotone on a nonempty subset of a set whose image is bounded above. -/
theorem support_mono {s t : Set (ι → ℝ)} (hs : s.Nonempty) (h : s ⊆ t) (u : ι → ℝ)
    (hbdd : BddAbove ((fun x => u ⬝ᵥ x) '' t)) : support s u ≤ support t u := by
  obtain ⟨x₀, hx₀⟩ := hs
  have hne' : ((fun x => u ⬝ᵥ x) '' s).Nonempty := ⟨_, x₀, hx₀, rfl⟩
  refine csSup_le hne' fun c hc => ?_
  obtain ⟨x, hx, rfl⟩ := hc
  exact le_csSup hbdd ⟨x, h hx, rfl⟩

/-- The dot product with a fixed vector is bounded on a compact set. -/
theorem bddAbove_image_dotProduct {K : Set (ι → ℝ)} (hK : IsCompact K) (u : ι → ℝ) :
    BddAbove ((fun x => u ⬝ᵥ x) '' K) := by
  have hc : Continuous fun y : ι → ℝ => u ⬝ᵥ y := by
    simp only [dotProduct]
    fun_prop
  exact (hK.image hc).bddAbove

/-- **[CP22, (6.3)]: the support of a face in a direction tilted along its normal.** For
compact nonempty `K` and any `c`, `h_{F(K,u)}(v − c u) = h_{F(K,u)}(v) − c h_K(u)`: on the face
`⟨u, ·⟩` equals `h_K(u)`. -/
theorem support_normalFace_sub_smul {K : Set (ι → ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (u v : ι → ℝ) (c : ℝ) :
    support (normalFace K u) (v - c • u) = support (normalFace K u) v - c * support K u := by
  have hF : IsCompact (normalFace K u) := isCompact_normalFace hK u
  have hFne : (normalFace K u).Nonempty := normalFace_nonempty hK hne u
  obtain ⟨z, hzF, hz⟩ := exists_support_eq hF hFne (v - c • u)
  have hu : ∀ y ∈ normalFace K u, u ⬝ᵥ y = support K u := fun y hy => support_eq_of_mem_normalFace hy
  have hzmax : ∀ y ∈ normalFace K u, v ⬝ᵥ y ≤ v ⬝ᵥ z := by
    intro y hy
    have h1 := le_support hF (u := v - c • u) hy
    rw [← hz] at h1
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      hu y hy, hu z hzF] at h1
    linarith
  rw [← hz, support_eq_of_isMax hzF hzmax, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    hu z hzF]

/-- **[CP22, (6.4)]: the support toward a neighboring facet.** If `x` lies in both `F(K, u)` and
`F(K, v)`, then the support of the face `F(K, u)` in the direction `v` is the support of `K`. -/
theorem support_normalFace_eq_of_mem {K : Set (ι → ℝ)} (hK : IsCompact K) {u v x : ι → ℝ}
    (hxu : x ∈ normalFace K u) (hxv : x ∈ normalFace K v) :
    support (normalFace K u) v = support K v := by
  have hbdd := bddAbove_image_dotProduct hK v
  apply le_antisymm
  · exact support_mono (normalFace_nonempty hK ⟨x, hxu.1⟩ u) (normalFace_subset K u) v hbdd
  · have h1 := le_support (isCompact_normalFace hK u) (u := v) hxu
    rw [← support_eq_of_mem_normalFace hxv]
    exact h1

/-- **[CP22, Lemma 6.6]**: if `F(K, u)` meets `F(K, v)`, then for every `c`,
`h_{F(K,u)}(v − c u) = h_K(v) − c h_K(u)`. -/
theorem support_normalFace_sub_smul_of_mem {K : Set (ι → ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    {u v x : ι → ℝ} (hxu : x ∈ normalFace K u) (hxv : x ∈ normalFace K v) (c : ℝ) :
    support (normalFace K u) (v - c • u) = support K v - c * support K u := by
  rw [support_normalFace_sub_smul hK hne u v c, support_normalFace_eq_of_mem hK hxu hxv]

section Projection

variable {m : ℕ}

/-- **The support of a projection**: for nonempty compact `F ⊂ ℝᵐ⁺¹` and `w ∈ ℝᵐ`,
`h_{π_j F}(w) = h_F(w′)` for `w′` the vector `w` with a zero inserted at `j`. -/
theorem support_image_removeNth {j : Fin (m + 1)} {F : Set (Fin (m + 1) → ℝ)} (hF : IsCompact F)
    (hne : F.Nonempty) (w : Fin m → ℝ) :
    support (Fin.removeNth j '' F) w = support F (Fin.insertNth j (0 : ℝ) w) := by
  have hlift : ∀ y : Fin (m + 1) → ℝ,
      (Fin.insertNth j (0 : ℝ) w : Fin (m + 1) → ℝ) ⬝ᵥ y = w ⬝ᵥ Fin.removeNth j y := by
    intro y
    have h := Fin.sum_univ_succAbove
      (fun i : Fin (m + 1) => (@Fin.insertNth m (fun _ => ℝ) j 0 w i) * y i) j
    rw [dotProduct, dotProduct]
    rw [h]
    simp
    exact Finset.sum_congr rfl fun i _ => rfl
  have hπc : IsCompact (Fin.removeNth j '' F) := by
    have heq : Fin.removeNth j '' F = (LinearMap.funLeft ℝ ℝ j.succAbove) '' F := rfl
    rw [heq]
    exact hF.image (LinearMap.funLeft ℝ ℝ j.succAbove).continuous_of_finiteDimensional
  have hπne : (Fin.removeNth j '' F).Nonempty := hne.image _
  obtain ⟨y', hy'F, hy'⟩ := exists_support_eq hF hne (Fin.insertNth j (0 : ℝ) w)
  apply le_antisymm
  · have h1 : ∀ z ∈ Fin.removeNth j '' F,
        w ⬝ᵥ z ≤ support F (Fin.insertNth j (0 : ℝ) w) := by
      rintro z ⟨y0, hy0, rfl⟩
      rw [← hlift y0]
      exact le_support hF hy0
    exact csSup_le ⟨_, Fin.removeNth j y', ⟨y', hy'F, rfl⟩, rfl⟩ fun c hc => by
      obtain ⟨z, hz, rfl⟩ := hc
      exact h1 z hz
  · rw [← hy', hlift y']
    exact le_csSup (bddAbove_image_dotProduct hπc w) ⟨Fin.removeNth j y', ⟨y', hy'F, rfl⟩, rfl⟩

end Projection

/-- **The face of a face toward a neighboring facet is the shared face.** If `x` lies in
`F(K, u)` and in `F(K, v)`, then `F(F(K, u), v) = F(K, u) ∩ F(K, v)`. -/
theorem normalFace_normalFace_eq_inter {K : Set (ι → ℝ)} {u v x : ι → ℝ}
    (hxu : x ∈ normalFace K u) (hxv : x ∈ normalFace K v) :
    normalFace (normalFace K u) v = normalFace K u ∩ normalFace K v := by
  ext z
  simp only [normalFace, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hzK, hzu⟩, hzmax⟩
    refine ⟨⟨hzK, hzu⟩, hzK, fun y hy => ?_⟩
    have h1 := hzmax x hxu
    have h2 := hxv.2 z hzK
    linarith [hxv.2 y hy]
  · rintro ⟨⟨hzK, hzu⟩, hzK', hzmax⟩
    exact ⟨⟨hzK, hzu⟩, fun y hy => hzmax y hy.1⟩

/-- **The face in the sum of two directions.** If `x` lies in `F(K, u)` and in `F(K, v)`, then
`F(K, u + v) = F(K, u) ∩ F(K, v)`. -/
theorem normalFace_add_eq_inter {K : Set (ι → ℝ)} {u v x : ι → ℝ}
    (hxu : x ∈ normalFace K u) (hxv : x ∈ normalFace K v) :
    normalFace K (u + v) = normalFace K u ∩ normalFace K v := by
  ext z
  simp only [normalFace, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hzK, hzmax⟩
    refine ⟨⟨hzK, fun y hy => ?_⟩, hzK, fun y hy => ?_⟩
    · have h1 := hzmax x hxu.1
      rw [add_dotProduct, add_dotProduct] at h1
      have h2 := hxu.2 z hzK
      have h3 := hxv.2 z hzK
      have h4 := hzmax y hy
      rw [add_dotProduct, add_dotProduct] at h4
      have h5 := hxu.2 y hy
      linarith
    · have h1 := hzmax x hxu.1
      rw [add_dotProduct, add_dotProduct] at h1
      have h2 := hxu.2 z hzK
      have h3 := hxv.2 z hzK
      have h4 := hzmax y hy
      rw [add_dotProduct, add_dotProduct] at h4
      have h5 := hxv.2 y hy
      linarith
  · rintro ⟨⟨hzK, hzu⟩, hzK', hzv⟩
    refine ⟨hzK, fun y hy => ?_⟩
    have h1 := hzu y hy
    have h2 := hzv y hy
    rw [add_dotProduct, add_dotProduct]
    linarith

/-! ### Dimensions -/

omit [Fintype ι] in
/-- The affine hull is monotone. -/
theorem vectorSpan_mono {s t : Set (ι → ℝ)} (h : s ⊆ t) : vectorSpan ℝ s ≤ vectorSpan ℝ t := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro z ⟨p, hp, q, hq, rfl⟩
  exact Submodule.subset_span ⟨p, h hp, q, h hq, rfl⟩

omit [Fintype ι] in
/-- The affine hull of a set contained in a submodule is contained in the submodule. -/
theorem vectorSpan_le {p : Submodule ℝ (ι → ℝ)} {s : Set (ι → ℝ)} (h : s ⊆ p) :
    vectorSpan ℝ s ≤ p := le_trans (vectorSpan_mono h) (by
      rw [vectorSpan_def, Submodule.span_le]
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      exact sub_mem ha hb)

/-- **A set in a hyperplane has an affine hull of dimension at most `n − 1`.** -/
theorem finrank_vectorSpan_le_of_hyperplane {S : Set (ι → ℝ)} {z : ι → ℝ} (hz : z ≠ 0)
    {c : ℝ} (hS : ∀ x ∈ S, z ⬝ᵥ x = c) :
    Module.finrank ℝ (vectorSpan ℝ S) ≤ Fintype.card ι - 1 := by
  classical
  set f : (ι → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ z with hf
  have hker : vectorSpan ℝ S ≤ LinearMap.ker f := by
    intro y hy
    rw [LinearMap.mem_ker]
    exact dotProduct_eq_zero_of_mem_vectorSpan hS y hy
  have hsurj : Function.Surjective f := by
    obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := Function.ne_iff.mp hz
    intro c
    refine ⟨Pi.single j (c / z j), ?_⟩
    show z ⬝ᵥ Pi.single j (c / z j) = c
    rw [dotProduct_single, mul_div_cancel₀ c hj]
  have hfr : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [hfr, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  have h2 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have h3 : Module.finrank ℝ (LinearMap.ker f) = Fintype.card ι - 1 := by omega
  calc Module.finrank ℝ (vectorSpan ℝ S) ≤ Module.finrank ℝ (LinearMap.ker f) :=
        Submodule.finrank_mono hker
    _ = Fintype.card ι - 1 := h3

/-- **A facet of a facet lies in a second facet.** Let `K` be a polytope with nonempty interior
in `ℝⁿ`, `n ≥ 2`, `F(K, u)` a facet and `G = F(F(K, u), v)` a face of it of dimension `n − 2`.
Then there is a direction `z ≠ 0` such that `F(K, z)` is a facet, `G = F(K, u) ∩ F(K, z)`, and
`F(K, z)` is a second facet: it has a point outside `F(K, u)`. -/
theorem exists_second_facet {K : Set (ι → ℝ)} (hK : IsPolytope K) (hint : (interior K).Nonempty)
    (hn : 2 ≤ Fintype.card ι) {u v : ι → ℝ}
    (hF : Module.finrank ℝ (vectorSpan ℝ (normalFace K u)) = Fintype.card ι - 1)
    (hG : Module.finrank ℝ (vectorSpan ℝ (normalFace (normalFace K u) v)) = Fintype.card ι - 2) :
    ∃ z : ι → ℝ, z ≠ 0 ∧
      normalFace (normalFace K u) v = normalFace K u ∩ normalFace K z ∧
      Module.finrank ℝ (vectorSpan ℝ (normalFace K z)) = Fintype.card ι - 1 ∧
      ∃ y ∈ normalFace K z, y ∉ normalFace K u := by
  classical
  obtain ⟨hKne, hKcpt, hKcvx⟩ := hK.isConvexBody
  obtain ⟨A, hA, hAne, rfl⟩ := hK
  set n := Fintype.card ι with hndef
  -- the face, the subface and a point of it
  set F := normalFace (convexHull ℝ A) u with hFdef
  set G := normalFace F v with hGdef
  have hFcpt : IsCompact F := isCompact_normalFace hKcpt u
  have hFne : F.Nonempty := normalFace_nonempty hKcpt hKne u
  have hGsub : G ⊆ F := normalFace_subset F v
  obtain ⟨x, hxG⟩ := normalFace_nonempty hFcpt hFne v
  have hxF : x ∈ F := hGsub hxG
  have hxK : x ∈ convexHull ℝ A := normalFace_subset _ u hxF
  have huF : ∀ y ∈ F, u ⬝ᵥ y = support (convexHull ℝ A) u := fun y hy =>
    support_eq_of_mem_normalFace hy
  -- the dimension of `K` is `n`
  have hKfull : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ A)) = n := by
    rw [(interior_nonempty_iff_finrank_vectorSpan hKcvx hKne).mp hint,
      Module.finrank_fintype_fun_eq_card]
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hu0 : u ≠ 0 := by
    intro hu0
    subst hu0
    have hFeq : F = convexHull ℝ A := by rw [hFdef, normalFace_zero]
    rw [hFeq, hKfull] at hF
    omega
  -- the generators on the face and off it
  set FA := normalFace A u with hFAdef
  have hFAsub : FA ⊆ A := normalFace_subset A u
  have hFA : FA.Finite := hA.subset hFAsub
  have hFconv : F = convexHull ℝ FA := normalFace_convexHull hA u
  have hFAne : FA.Nonempty := by
    have : F.Nonempty = (convexHull ℝ FA).Nonempty := by rw [hFconv]
    rw [this] at hFne
    exact convexHull_nonempty_iff.mp hFne
  have hFAF : ∀ a ∈ FA, a ∈ F := fun a ha => hFconv ▸ subset_convexHull ℝ FA ha
  have hFAv : ∀ a ∈ FA, v ⬝ᵥ a ≤ v ⬝ᵥ x := fun a ha => hxG.2 a (hFAF a ha)
  have hFAu : ∀ a ∈ FA, u ⬝ᵥ a = support (convexHull ℝ A) u := fun a ha => huF a (hFAF a ha)
  -- a generator off the face
  have hA2ne : (A \ FA).Nonempty := by
    by_contra hcon
    have hsub : convexHull ℝ A ⊆ F := by
      rw [hFconv]
      refine convexHull_mono fun a ha => ?_
      by_cases hfa : a ∈ FA
      · exact hfa
      · exact absurd ⟨a, ha, hfa⟩ hcon
    have hle : vectorSpan ℝ (convexHull ℝ A) ≤ vectorSpan ℝ F := vectorSpan_mono hsub
    have h5 := Submodule.finrank_mono hle
    omega
  -- a generator off the face is strictly below the supporting hyperplane
  have hoff : ∀ a ∈ A \ FA, u ⬝ᵥ a < support (convexHull ℝ A) u := by
    intro a ha
    obtain ⟨haA, haFA⟩ := ha
    have hle : u ⬝ᵥ a ≤ support (convexHull ℝ A) u :=
      le_support hKcpt (u := u) (subset_convexHull ℝ A haA)
    by_contra hne
    have heq : u ⬝ᵥ a = support (convexHull ℝ A) u := le_antisymm hle (not_lt.mp hne)
    apply haFA
    refine ⟨haA, fun b hb => ?_⟩
    rw [heq]
    exact le_support hKcpt (u := u) (subset_convexHull ℝ A hb)
  -- the critical tilt `τ`: the largest one for which the generators off the face stay below `x`
  obtain ⟨y, hymem, hymax⟩ :=
    Set.exists_max_image (A \ FA)
      (fun a => (v ⬝ᵥ a - v ⬝ᵥ x) / (support (convexHull ℝ A) u - u ⬝ᵥ a)) (hA.sdiff (t := FA)) hA2ne
  have hyA : y ∈ A := hymem.1
  have hyoff := hoff y hymem
  have hden : 0 < support (convexHull ℝ A) u - u ⬝ᵥ y := sub_pos.mpr hyoff
  set τ : ℝ := (v ⬝ᵥ y - v ⬝ᵥ x) / (support (convexHull ℝ A) u - u ⬝ᵥ y) with hτdef
  set z : ι → ℝ := v + τ • u with hzdef
  -- `x` maximizes `z` over `K`
  have hzxK : u ⬝ᵥ x = support (convexHull ℝ A) u := huF x hxF
  have hdot : ∀ w : ι → ℝ, z ⬝ᵥ w = v ⬝ᵥ w + τ * (u ⬝ᵥ w) := by
    intro w
    rw [hzdef, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hzyx : z ⬝ᵥ y = z ⬝ᵥ x := by
    rw [hdot, hdot, hzxK]
    have h1 : τ * (support (convexHull ℝ A) u - u ⬝ᵥ y) = v ⬝ᵥ y - v ⬝ᵥ x :=
      div_mul_cancel₀ _ hden.ne'
    linarith
  have hzx : ∀ a ∈ A, z ⬝ᵥ a ≤ z ⬝ᵥ x := by
    intro a haA
    rw [hdot, hdot, hzxK]
    by_cases hfa : a ∈ FA
    · have h1 := hFAv a hfa
      rw [hFAu a hfa]
      linarith
    · have h1 : (v ⬝ᵥ a - v ⬝ᵥ x) / (support (convexHull ℝ A) u - u ⬝ᵥ a) ≤ τ :=
        hymax a ⟨haA, hfa⟩
      have h2 : 0 < support (convexHull ℝ A) u - u ⬝ᵥ a := sub_pos.mpr (hoff a ⟨haA, hfa⟩)
      have h3 := (div_le_iff₀ h2).mp h1
      linarith
  have hKle : ∀ w ∈ convexHull ℝ A, z ⬝ᵥ w ≤ z ⬝ᵥ x := fun w hw =>
    convexHull_min hzx (convex_dotProduct_le z _) hw
  have hzG : ∀ g ∈ G, z ⬝ᵥ g = z ⬝ᵥ x := by
    intro g hg
    rw [hdot, hdot, hzxK, huF g (hGsub hg), dotProduct_eq_of_mem_normalFace hxG hg]
  have hGz : G ⊆ normalFace (convexHull ℝ A) z := fun g hg =>
    ⟨normalFace_subset _ u (hGsub hg), fun w hw => (hKle w hw).trans_eq (hzG g hg).symm⟩
  have hyz : y ∈ normalFace (convexHull ℝ A) z :=
    ⟨subset_convexHull ℝ A hyA, fun w hw => (hKle w hw).trans_eq hzyx.symm⟩
  have hyout : y ∉ normalFace (convexHull ℝ A) u := by
    intro hy
    have h1 := hy.2 x hxK
    rw [hzxK] at h1
    linarith
  have hz0 : z ≠ 0 := by
    intro hz0
    have h1 : v + τ • u = 0 := hz0
    have hv : ∀ w ∈ F, v ⬝ᵥ w = v ⬝ᵥ x := by
      intro w hwF
      rw [eq_neg_iff_add_eq_zero.mpr h1]
      simp only [neg_dotProduct, smul_dotProduct, smul_eq_mul, huF w hwF, hzxK]
    have hFG : F ⊆ G := fun g hgF => ⟨hgF, fun w hwF => by rw [hv g hgF, hv w hwF]⟩
    have hle := Submodule.finrank_mono (vectorSpan_mono hFG)
    omega
  -- the second facet is a facet: at most `n - 1`, since it lies in a hyperplane
  have hFz_le : Module.finrank ℝ (vectorSpan ℝ (normalFace (convexHull ℝ A) z)) ≤ n - 1 :=
    finrank_vectorSpan_le_of_hyperplane hz0 (fun g hg => support_eq_of_mem_normalFace hg)
  -- and at least `n - 1`: it contains the face `G` and the point `y` off the hyperplane of `F`
  set W := vectorSpan ℝ (normalFace (convexHull ℝ A) z) with hWdef
  have hVW : vectorSpan ℝ G ≤ W := vectorSpan_mono hGz
  have hdx : y - x ∈ W := by
    rw [hWdef, vectorSpan_def]
    exact Submodule.subset_span ⟨y, hyz, x, hGz hxG, rfl⟩
  set g : W →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ u).comp W.subtype with hgdef
  have hgval : g ⟨y - x, hdx⟩ = u ⬝ᵥ y - support (convexHull ℝ A) u := by
    simp only [hgdef, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
    show u ⬝ᵥ (y - x) = _
    rw [dotProduct_sub, hzxK]
  have hg0 : g ⟨y - x, hdx⟩ ≠ 0 := by
    rw [hgval]
    linarith
  have hgsurj : Function.Surjective g := by
    intro c
    refine ⟨(c / g ⟨y - x, hdx⟩) • ⟨y - x, hdx⟩, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hg0]
  have hgrange : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hgsurj
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [hgrange, finrank_top, Module.finrank_self] at h1
  -- `g` vanishes on the direction space of `G`, on which `⟨u, ·⟩` is zero
  have hker : LinearMap.range (Submodule.inclusion hVW) ≤ LinearMap.ker g := by
    intro p hp
    obtain ⟨q, rfl⟩ := LinearMap.mem_range.mp hp
    have hco : g (Submodule.inclusion hVW q) = u ⬝ᵥ (q : ι → ℝ) := rfl
    rw [LinearMap.mem_ker, hco]
    exact dotProduct_eq_zero_of_mem_vectorSpan (fun w hwF => huF w (hGsub hwF)) q q.2
  have hfr : Module.finrank ℝ ↥(LinearMap.range (Submodule.inclusion hVW)) =
      Module.finrank ℝ ↥(vectorSpan ℝ G) :=
    LinearMap.finrank_range_of_inj (Submodule.inclusion_injective hVW)
  have hWge : n - 1 ≤ Module.finrank ℝ ↥W := by
    have h2 := Submodule.finrank_mono hker
    omega
  refine ⟨z, hz0, ?_, le_antisymm hFz_le hWge, y, hyz, hyout⟩
  ext g
  constructor
  · intro hg
    exact ⟨hGsub hg, hGz hg⟩
  · rintro ⟨hgF, hgz⟩
    refine ⟨hgF, fun w hwF => ?_⟩
    have hle1 := hKle g (normalFace_subset _ u hgF)
    have hle2 := hgz.2 x hxK
    have heq : z ⬝ᵥ g = z ⬝ᵥ x := le_antisymm hle1 hle2
    have h3 : v ⬝ᵥ g = v ⬝ᵥ x := by
      rw [hdot, hdot, huF g hgF, hzxK] at heq
      linarith
    rw [h3]
    exact hxG.2 w hwF

/-- **A face contained in a facet is a face of the facet.** If `K` is compact and nonempty and
`G = F(K, w) ⊆ F(K, u)`, then `G = F(F(K, u), w)`. -/
theorem normalFace_normalFace_eq_of_subset {K : Set (ι → ℝ)} (hKc : IsCompact K) (hne : K.Nonempty)
    {u w : ι → ℝ} (hsub : normalFace K w ⊆ normalFace K u) :
    normalFace (normalFace K u) w = normalFace K w := by
  obtain ⟨x, hx⟩ := normalFace_nonempty hKc hne w
  rw [normalFace_normalFace_eq_inter (hsub hx) hx]
  apply Subset.antisymm inter_subset_right
  exact fun y hy => ⟨hsub hy, hy⟩

/-! ### Mixed volumes under a linear isomorphism -/

section Linear

variable {n : ℕ}

/-- **A linear isomorphism multiplies the mixed volumes by the absolute value of its
determinant**: for polytopes `K, L ⊂ ℝⁿ` and `F : ℝⁿ ≃ₗ ℝⁿ`,
`V_i(F K, F L) = |det F| · V_i(K, L)`. -/
theorem mixedVolume_image (F : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (K L : Set (Fin n → ℝ)) (i : ℕ) :
    mixedVolume (F '' K) (F '' L) i =
      |LinearMap.det (F : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| * mixedVolume K L i := by
  classical
  by_cases hKL : IsPolytope K ∧ IsPolytope L ∧ i ≤ n
  · obtain ⟨hK, hL, hi⟩ := hKL
    have hFK : IsPolytope (F '' K) := hK.image _
    have hFL : IsPolytope (F '' L) := hL.image _
    have hvol : ∀ a b : ℝ, 0 < a → 0 < b →
        volume (a • (F '' K) + b • (F '' L)) =
          ENNReal.ofReal (∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * a ^ (n - j) * b ^ j *
              (|LinearMap.det (F : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| * mixedVolume K L j)) := by
      intro a b ha hb
      have himg : a • (F '' K) + b • (F '' L) =
          (F : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) '' (a • K + b • L) :=
        (image_smul_add_smul (F : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) a b K L).symm
      rw [himg, Measure.addHaar_image_linearMap volume _ _,
        volume_smul_add_smul_eq_mixedVolume hK hL ha hb,
        ← ENNReal.ofReal_mul
          (abs_nonneg (LinearMap.det (F : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))))]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h := mixedVolume_unique hFK hFL
      (fun j => |LinearMap.det (F : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| * mixedVolume K L j)
      (fun j => mul_nonneg (abs_nonneg (LinearMap.det (F : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))))
        (mixedVolume_nonneg K L j)) hvol i hi
    exact h.symm
  · have hpre : ∀ M : Set (Fin n → ℝ), IsPolytope (F '' M) → IsPolytope M := by
      intro M hM
      have himg : F.symm '' (F '' M) = M := by
        ext x
        simp
      have h1 : IsPolytope (F.symm '' (F '' M)) := hM.image _
      rw [himg] at h1
      exact h1
    have h0 : mixedVolume (F '' K) (F '' L) i = 0 := by
      unfold mixedVolume
      split_ifs with h
      · exact absurd ⟨hpre K h.1, hpre L h.2.1, h.2.2⟩ hKL
      · rfl
    have h0' : mixedVolume K L i = 0 := by
      unfold mixedVolume
      rw [dite_eq_right hKL]
    rw [h0, h0']
    simp

/-- **Mixed volumes scale as volumes do.** Let `P` be a polytope and `Q` any set, both contained
in a submodule `V` of `ℝⁿ`, and let `φ, ψ : ℝⁿ → ℝᵐ` be linear maps that are injective on `V`,
with `φ P` and `ψ P` of nonempty interior. Then for every `k`,
`V_k(φ P, φ Q) · vol(ψ P) = V_k(ψ P, ψ Q) · vol(φ P)`: both the mixed volumes and the volumes
are multiplied by the same determinant when the identification of `V` with `ℝᵐ` is changed. -/
theorem mixedVolume_comp_smul_volume {n m : ℕ} (φ ψ : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (V : Submodule ℝ (Fin n → ℝ)) {P Q : Set (Fin n → ℝ)} (hP : IsPolytope P)
    (hPV : P ⊆ V) (hQV : Q ⊆ V) (hψ : ∀ x ∈ V, ψ x = 0 → x = 0)
    (hφint : (interior (φ '' P)).Nonempty) (hψint : (interior (ψ '' P)).Nonempty) (k : ℕ) :
    ENNReal.ofReal (mixedVolume (φ '' P) (φ '' Q) k) * volume (ψ '' P) =
      ENNReal.ofReal (mixedVolume (ψ '' P) (ψ '' Q) k) * volume (φ '' P) := by
  classical
  have hPc : Convex ℝ P := hP.isConvexBody.2.2
  have hPne : P.Nonempty := hP.isConvexBody.1
  -- the image of `V` under `ψ`, resp. `φ`, is everything
  have hrange : ∀ f : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ), (interior (f '' P)).Nonempty →
      LinearMap.range (f.comp V.subtype) = ⊤ := by
    intro f hf
    have h1 : Module.finrank ℝ (vectorSpan ℝ (f '' P)) = m :=
      (interior_nonempty_iff_finrank_vectorSpan_fin (hPc.linear_image f) (hPne.image f)).mp hf
    have h2 : vectorSpan ℝ (f '' P) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [h1, finrank_fin_fun]
    have h3 : vectorSpan ℝ (f '' P) = Submodule.map f (vectorSpan ℝ P) := by
      have h4 := AffineMap.map_vectorSpan (k := ℝ) f.toAffineMap (s := P)
      rw [LinearMap.coe_toAffineMap, LinearMap.toAffineMap_linear] at h4
      exact h4.symm
    have h5 : LinearMap.range (f.comp V.subtype) = Submodule.map f V := by
      rw [LinearMap.range_eq_map, Submodule.map_comp, Submodule.map_subtype_top]
    rw [h5]
    refine le_antisymm (by simp) ?_
    rw [← h2, h3]
    exact Submodule.map_mono (vectorSpan_le hPV)
  have hψV : LinearMap.range (ψ.comp V.subtype) = ⊤ := hrange ψ hψint
  have hφV : LinearMap.range (φ.comp V.subtype) = ⊤ := hrange φ hφint
  -- the restrictions of `ψ` and `φ` to `V` are bijective
  have hψinj : Function.Injective (ψ.comp V.subtype) := by
    intro x y hxy
    apply Subtype.ext
    have h2 : (x : Fin n → ℝ) - (y : Fin n → ℝ) ∈ V := sub_mem x.2 y.2
    have h3 : ψ ((x : Fin n → ℝ) - (y : Fin n → ℝ)) = 0 := by
      rw [map_sub]
      have h4 : ψ (x : Fin n → ℝ) = ψ (y : Fin n → ℝ) := hxy
      rw [h4, sub_self]
    exact sub_eq_zero.mp (hψ _ h2 h3)
  set S : ↥V ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.ofBijective (ψ.comp V.subtype) ⟨hψinj, LinearMap.range_eq_top.mp hψV⟩
    with hSdef
  have hfinrank : Module.finrank ℝ ↥V = m := by
    have h1 := S.finrank_eq
    rw [finrank_fin_fun] at h1
    exact h1
  have hφ0 : ∀ x ∈ V, φ x = 0 → x = 0 := by
    have hker : LinearMap.ker (φ.comp V.subtype) = ⊥ := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (φ.comp V.subtype)
      rw [hφV, finrank_top, hfinrank, finrank_fin_fun] at h1
      have h2 : Module.finrank ℝ ↥(LinearMap.ker (φ.comp V.subtype)) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp h2
    rw [LinearMap.ker_eq_bot'] at hker
    intro x hx hx0
    exact congrArg (fun z : ↥V => (z : Fin n → ℝ)) (hker ⟨x, hx⟩ hx0)
  have hφinj : Function.Injective (φ.comp V.subtype) := by
    intro x y hxy
    apply Subtype.ext
    have h2 : (x : Fin n → ℝ) - (y : Fin n → ℝ) ∈ V := sub_mem x.2 y.2
    have h3 : φ ((x : Fin n → ℝ) - (y : Fin n → ℝ)) = 0 := by
      rw [map_sub]
      have h4 : φ (x : Fin n → ℝ) = φ (y : Fin n → ℝ) := hxy
      rw [h4, sub_self]
    exact sub_eq_zero.mp (hφ0 _ h2 h3)
  set E : ↥V ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.ofBijective (φ.comp V.subtype) ⟨hφinj, LinearMap.range_eq_top.mp hφV⟩
    with hEdef
  set T : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.trans S.symm E with hTdef
  -- `φ` is `T ∘ ψ` on `V`
  have hTψ : ∀ x ∈ V, T (ψ x) = φ x := by
    intro x hx
    have h1 : S ⟨x, hx⟩ = ψ x := rfl
    have h2 : S.symm (ψ x) = ⟨x, hx⟩ := by
      rw [← h1, LinearEquiv.symm_apply_apply]
    rw [hTdef, LinearEquiv.trans_apply, h2]
    rfl
  have himgP : T '' (ψ '' P) = φ '' P := by
    ext y
    constructor
    · rintro ⟨z, ⟨x, hxP, rfl⟩, rfl⟩
      exact ⟨x, hxP, (hTψ x (hPV hxP)).symm⟩
    · rintro ⟨x, hxP, rfl⟩
      exact ⟨ψ x, ⟨x, hxP, rfl⟩, hTψ x (hPV hxP)⟩
  have himgQ : T '' (ψ '' Q) = φ '' Q := by
    ext y
    constructor
    · rintro ⟨z, ⟨x, hxQ, rfl⟩, rfl⟩
      exact ⟨x, hxQ, (hTψ x (hQV hxQ)).symm⟩
    · rintro ⟨x, hxQ, rfl⟩
      exact ⟨ψ x, ⟨x, hxQ, rfl⟩, hTψ x (hQV hxQ)⟩
  have hco : T '' (ψ '' P) = (T : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) '' (ψ '' P) := rfl
  rw [← himgP, ← himgQ, mixedVolume_image, hco, Measure.addHaar_image_linearMap volume _ _,
    ENNReal.ofReal_mul (abs_nonneg _)]
  ring

/-- **Mixed volumes scale as volumes do**, for polytopes containing the origin: the submodule
is the sum of their direction spaces. -/
theorem mixedVolume_comp_smul_volume' {n m : ℕ} (φ ψ : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    {P Q : Set (Fin n → ℝ)} (hP : IsPolytope P) (hP0 : (0 : Fin n → ℝ) ∈ P)
    (hQ0 : (0 : Fin n → ℝ) ∈ Q)
    (hψ : ∀ x ∈ vectorSpan ℝ P ⊔ vectorSpan ℝ Q, ψ x = 0 → x = 0)
    (hφint : (interior (φ '' P)).Nonempty) (hψint : (interior (ψ '' P)).Nonempty) (k : ℕ) :
    ENNReal.ofReal (mixedVolume (φ '' P) (φ '' Q) k) * volume (ψ '' P) =
      ENNReal.ofReal (mixedVolume (ψ '' P) (ψ '' Q) k) * volume (φ '' P) :=
  mixedVolume_comp_smul_volume φ ψ (vectorSpan ℝ P ⊔ vectorSpan ℝ Q) hP
    (fun x hx => (le_sup_left : vectorSpan ℝ P ≤ _) (Submodule.subset_span
      (show x ∈ P -ᵥ P from ⟨x, hx, 0, hP0, by simp⟩)))
    (fun x hx => (le_sup_right : vectorSpan ℝ Q ≤ _) (Submodule.subset_span
      (show x ∈ Q -ᵥ Q from ⟨x, hx, 0, hQ0, by simp⟩)))
    hψ hφint hψint k

end Linear

end PosetSharedMiddle
