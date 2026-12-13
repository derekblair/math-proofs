import MathProofs.PosetSharedMiddle.ACPP.Pyramid
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Faces of strongly isomorphic polytopes, and facets

The proof of the Alexandrov–Fenchel inequality in [CP22, §6.4–6.5] is an induction on the
dimension `m`, in which the mixed volume matrix of a polytope in an a-type is fed by the matrices
of its facets, which are `(m − 1)`-dimensional polytopes in the same position. This file proves
the facts about faces that such an induction needs: the part of [CP22, §6.2] that precedes the
mixed volume matrices. The mixed volume matrices themselves are not formalized, and nothing here
is applied to mixed volumes.

* `normalFace_normalFace`: the face of a face is a face. If every point of `K` outside the face
  `F(K, u)` satisfies `⟨v, x⟩ − M < τ (h − ⟨u, x⟩)`, where `h` is the common value of `⟨u, ·⟩` on
  `F(K, u)` and `M` the largest value of `⟨v, ·⟩` on it, then `F(F(K, u), v) = F(K, v + τu)`.
  For a polytope such a `τ` exists, and any larger `τ` works as well
  (`exists_normalFace_normalFace_eq_normalFace`).
* `StronglyIsomorphic.face` ([CP22, Lemma 6.5]): faces of strongly isomorphic polytopes in
  the same direction are strongly isomorphic.
* `normalFace_removeNth_image`, `finrank_vectorSpan_removeNth_image`: the projection `π_j` that
  deletes a coordinate `j` with `u_j ≠ 0` maps the faces of a set in a hyperplane `⟨u, x⟩ = c`
  to faces of the projection and keeps the dimension of its affine hull
  (`finrank_vectorSpan_removeNth_image_normalFace`); `pyramidMap u j` is injective when
  `u_j ≠ 0` (`injective_pyramidMap`).
* `StronglyIsomorphic.removeNth_image`, `StronglyIsomorphic.facet_removeNth_image`: the
  projected faces, and facets, of strongly isomorphic polytopes are strongly isomorphic
  ([CP22, Lemma 6.5] without the simplicity); a projected facet is an `m`-dimensional polytope
  (`interior_removeNth_image_normalFace_nonempty`).
* `exists_facet_of_mem_interior`: a polytope with `0` in its interior has a facet, a face whose
  affine hull has dimension `n − 1` (`finrank_vectorSpan_normalFace_le`: no face has a larger
  one); such a facet has a projection with nonempty interior
  (`exists_facet_removeNth_image_of_mem_interior`).
* `interior_nonempty_iff_finrank_vectorSpan`: a nonempty convex set has a nonempty interior if
  and only if its affine hull is the whole space. So a polytope of positive volume has
  nonempty interior (`interior_nonempty_of_volume_pos`), and so does one whose affine hull is
  `ℝⁿ` (`interior_nonempty_of_finrank_vectorSpan`); a nonempty convex set with nonempty
  interior spans (`span_eq_top_of_interior_nonempty`).

The support function `h_K(u)` is `Support.lean`; the mixed volume recursion [CP22, Lemma 6.8]
and the positivity of mixed volumes [CP22, Lemma 6.3] that use these facts are
`MixedVolumeRecursion.lean`.

## Sources

[CP22] S. H. Chan, I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1, §6.2:
"Denote by `F(P, u)` the face of the polytope `P` with normal direction `u ∈ S^{n−1}`." "**Lemma
6.5** (cf. [Sch14, Lemma 2.4.10]). Let `P₁, P₂ ∈ A` be simple strongly isomorphic `m`-dimensional
polytopes. Suppose `F₁` and `F₂` are facets of `P₁` and `P₂` corresponding to the same normal
direction. Then `F₁` and `F₂` are simple, strongly isomorphic `(m−1)`-dimensional polytopes."
Its proof: "Let `F′₁` and `F′₂` be faces of `F₁` and `F₂` with the same unit normal direction. Then
there exists `u ∈ S^{n−1}`, such that `F′₁` and `F′₂` are faces of `P₁` and `P₂` with the normal
direction `u`. Since `P₁` and `P₂` are strongly isomorphic, it then follows that
`dim F′₁ = dim F(P₁, u) = dim F(P₂, u) = dim F′₂`, as desired." The step "there exists `u`" is
`normalFace_normalFace`. Neither the simplicity nor the facet hypothesis is used: the lemma
holds for any strongly isomorphic polytopes and any face in a common direction. The definition of
an `m`-dimensional polytope, "A convex polytope `P ⊂ W` is called `m`-dimensional if it has
nonempty interior", is `interior_nonempty_iff_finrank_vectorSpan`: for a convex set in `ℝᵐ` this
is the statement that its affine hull has dimension `m`.

Lemma 6.7: "we may assume that the origin `0` is contained in the interior of `P`. Then `P` is the
union of the pyramids `conv(F⟨i⟩ ∪ {0})`, `1 ≤ i ≤ d`, which have disjoint interiors." This is
`volume_eq_sum_volume_pyramid` (`Pyramid.lean`); it is used here to prove that a polytope with
`0` in its interior has a facet.

[Sch14] R. Schneider, *Convex bodies: the Brunn–Minkowski theory*, 2nd ed., Cambridge University
Press, 2014 (cited by [CP22]; not consulted).
-/

namespace PosetSharedMiddle

open MeasureTheory Set
open scoped Pointwise

/-! ### The face of a face -/

section FaceOfFace

variable {ι : Type*} [Fintype ι]

/-- All points of a face have the same value of `⟨u, ·⟩`. -/
theorem dotProduct_eq_of_mem_normalFace {K : Set (ι → ℝ)} {u : ι → ℝ} {x y : ι → ℝ}
    (hx : x ∈ normalFace K u) (hy : y ∈ normalFace K u) : u ⬝ᵥ x = u ⬝ᵥ y :=
  le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)

/-- `F(K, 0) = K`. -/
theorem normalFace_zero (K : Set (ι → ℝ)) : normalFace K 0 = K := by
  ext x; simp [normalFace]

/-- An open half-space is convex. -/
theorem convex_dotProduct_lt (u : ι → ℝ) (c : ℝ) : Convex ℝ {x : ι → ℝ | u ⬝ᵥ x < c} := by
  intro x hx y hy t s ht hs hts
  have hxy : u ⬝ᵥ x < c := hx
  have hyy : u ⬝ᵥ y < c := hy
  rw [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  by_cases hs0 : s = 0
  · have ht1 : t = 1 := by linarith [hts]
    subst hs0
    subst ht1
    simp [hxy]
  · have h1 : t * (u ⬝ᵥ x) ≤ t * c := mul_le_mul_of_nonneg_left hxy.le ht
    have h2 : s * (u ⬝ᵥ y) < s * c := mul_lt_mul_of_pos_left hyy (lt_of_le_of_ne hs (Ne.symm hs0))
    have h3 : t * (u ⬝ᵥ x) + s * (u ⬝ᵥ y) < (t + s) * c := by rw [add_mul]; linarith
    rw [hts, one_mul] at h3
    exact h3

/-- `⟨v + τw, x⟩ = ⟨v, x⟩ + τ⟨w, x⟩`. -/
theorem dotProduct_add_smul (v w : ι → ℝ) (τ : ℝ) (x : ι → ℝ) :
    (v + τ • w) ⬝ᵥ x = v ⬝ᵥ x + τ * (w ⬝ᵥ x) := by
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]

/-- Every point `y ∈ K` with `⟨u, y⟩ = h` lies in a face on which `⟨u, ·⟩` has the value `h`. -/
theorem mem_normalFace_of_dotProduct_eq {K : Set (ι → ℝ)} {u : ι → ℝ} {h : ℝ}
    {x y : ι → ℝ} (hx : x ∈ normalFace K u) (hyh : u ⬝ᵥ x = h) (hy : y ∈ K) (hyeq : u ⬝ᵥ y = h) :
    y ∈ normalFace K u :=
  ⟨hy, fun z hz => hyeq ▸ ((hx.2 z hz).trans_eq hyh)⟩

/-- **The face of a face is a face.** Let `u, v` be directions and `K` a set whose face
`F(K, u)` is nonempty. Let `h` be the common value of `⟨u, ·⟩` on `F(K, u)` and `M` a value of
`⟨v, ·⟩` on it that is at least its value at every point of the face. If
`⟨v, x⟩ − M < τ (h − ⟨u, x⟩)` for every `x ∈ K` with `⟨u, x⟩ < h`, then
`F(F(K, u), v) = F(K, v + τu)`. -/
theorem normalFace_normalFace {K : Set (ι → ℝ)} {u v : ι → ℝ}
    {h M τ : ℝ} (hh : ∀ x ∈ normalFace K u, u ⬝ᵥ x = h)
    (hMex : ∃ x ∈ normalFace K u, v ⬝ᵥ x = M ∧ ∀ y ∈ normalFace K u, v ⬝ᵥ y ≤ M)
    (hτ : ∀ x ∈ K, u ⬝ᵥ x < h → v ⬝ᵥ x - M < τ * (h - u ⬝ᵥ x)) :
    normalFace (normalFace K u) v = normalFace K (v + τ • u) := by
  obtain ⟨xM, hxM, hvM, hM⟩ := hMex
  apply Subset.antisymm
  · -- a point of the face of the face maximizes `v + τu` on `K`
    rintro z ⟨hz, hzmax⟩
    refine ⟨hz.1, fun y hy => ?_⟩
    have hzh : u ⬝ᵥ z = h := hh z hz
    rw [dotProduct_add_smul, dotProduct_add_smul, hzh]
    by_cases hyF : u ⬝ᵥ y = h
    · have h1 := hzmax y (mem_normalFace_of_dotProduct_eq hxM (hh xM hxM) hy hyF)
      rw [hyF]
      linarith
    · have hylt : u ⬝ᵥ y < h :=
        lt_of_le_of_ne ((hxM.2 y hy).trans_eq (hh xM hxM)) hyF
      have h1 := hτ y hy hylt
      have h2 := mul_sub τ h (u ⬝ᵥ y)
      linarith [hzmax xM hxM]
  · -- a point of `K` maximizing `v + τu` lies in the face and maximizes `v` on it
    rintro z ⟨hz, hzmax⟩
    have hzF : z ∈ normalFace K u := by
      by_contra hzF
      have hzlt : u ⬝ᵥ z < h :=
        lt_of_le_of_ne ((hxM.2 z hz).trans_eq (hh xM hxM)) fun heq =>
          hzF (mem_normalFace_of_dotProduct_eq hxM (hh xM hxM) hz heq)
      have h1 := hτ z hz hzlt
      have h2 := mul_sub τ h (u ⬝ᵥ z)
      have hle := hzmax xM hxM.1
      rw [dotProduct_add_smul, dotProduct_add_smul, hh xM hxM, hvM] at hle
      linarith
    refine ⟨hzF, fun x hx => ?_⟩
    have hle := hzmax x hx.1
    rw [dotProduct_add_smul, dotProduct_add_smul, hh z hzF, hh x hx] at hle
    linarith

/-- Under the hypotheses of `normalFace_normalFace`, any larger `τ` works as well. -/
theorem normalFace_normalFace_of_le {K : Set (ι → ℝ)} {u v : ι → ℝ}
    {h M τ τ' : ℝ} (hτ : τ ≤ τ') (hh : ∀ x ∈ normalFace K u, u ⬝ᵥ x = h)
    (hMex : ∃ x ∈ normalFace K u, v ⬝ᵥ x = M ∧ ∀ y ∈ normalFace K u, v ⬝ᵥ y ≤ M)
    (h : ∀ x ∈ K, u ⬝ᵥ x < h → v ⬝ᵥ x - M < τ * (h - u ⬝ᵥ x)) :
    normalFace (normalFace K u) v = normalFace K (v + τ' • u) :=
  normalFace_normalFace hh hMex fun x hx hlt =>
    lt_of_lt_of_le (h x hx hlt)
      (mul_le_mul_of_nonneg_right hτ (sub_nonneg.mpr (le_of_lt hlt)))

/-- **For a polytope, the face of a face is a face of the polytope.** Let `K` be a polytope and
`u, v` directions. There is a `τ ≥ 0` such that `F(F(K, u), v) = F(K, v + τu)`, and the same
holds with any larger `τ` in place of `τ`. The proof: for `K = conv A`, the generators off the
face `F(K, u)` satisfy `⟨u, a⟩ < h`, and `τ` exceeds `⟨v, a⟩ − M` divided by `h − ⟨u, a⟩` for
each of them. -/
theorem exists_normalFace_normalFace_eq_normalFace {K : Set (ι → ℝ)} (hK : IsPolytope K)
    (u v : ι → ℝ) :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∀ τ' : ℝ, τ ≤ τ' →
      normalFace (normalFace K u) v = normalFace K (v + τ' • u) := by
  classical
  obtain ⟨A, hA, hne, rfl⟩ := hK
  obtain ⟨x₀, hx₀, hmax⟩ := Set.exists_max_image A (fun x => u ⬝ᵥ x) hA hne
  set h := u ⬝ᵥ x₀ with hh
  have hA₁fin : (normalFace A u).Finite := hA.subset (normalFace_subset A u)
  have hA₂fin : (A \ normalFace A u).Finite := hA.sdiff
  set s₂ : Finset (ι → ℝ) := hA₂fin.toFinset with hs₂
  have hs₂mem : ∀ a : ι → ℝ, a ∈ s₂ ↔ a ∈ A \ normalFace A u := by
    intro a
    rw [hs₂, Set.Finite.mem_toFinset hA₂fin]
  have hA₁mem : ∀ a ∈ normalFace A u, u ⬝ᵥ a = h := fun a ha => le_antisymm (hmax a ha.1) (ha.2 x₀ hx₀)
  have hA₂mem : ∀ a ∈ s₂, u ⬝ᵥ a < h := by
    intro a ha
    obtain ⟨haA, haN⟩ := (hs₂mem a).mp ha
    exact lt_of_le_of_ne (hmax a haA) fun heq => haN ⟨haA, fun z hz => heq ▸ hmax z hz⟩
  have hx₀A₁ : x₀ ∈ normalFace A u := ⟨hx₀, fun z hz => hmax z hz⟩
  have hconvle : convexHull ℝ A ⊆ {x | u ⬝ᵥ x ≤ h} :=
    convexHull_min (fun x hx => hmax x hx) (convex_dotProduct_le u h)
  have hx₀F : x₀ ∈ normalFace (convexHull ℝ A) u :=
    ⟨subset_convexHull ℝ A hx₀, fun z hz => hconvle hz⟩
  have hFh : ∀ x ∈ normalFace (convexHull ℝ A) u, u ⬝ᵥ x = h :=
    fun x hx => dotProduct_eq_of_mem_normalFace hx hx₀F
  have hF : normalFace (convexHull ℝ A) u = convexHull ℝ (normalFace A u) := normalFace_convexHull hA u
  obtain ⟨xM, hxM, hmaxv⟩ := Set.exists_max_image (normalFace A u) (fun x => v ⬝ᵥ x)
    hA₁fin ⟨x₀, hx₀A₁⟩
  set M := v ⬝ᵥ xM with hM
  set τ : ℝ := 1 + ∑ a ∈ s₂, |v ⬝ᵥ a - M| / (h - u ⬝ᵥ a) with hτdef
  have hterm0 : ∀ a ∈ s₂, 0 ≤ |v ⬝ᵥ a - M| / (h - u ⬝ᵥ a) := fun a ha =>
    div_nonneg (abs_nonneg _) (sub_nonneg.mpr (hA₂mem a ha).le)
  have hτ0 : 0 ≤ τ := by
    rw [hτdef]
    have := Finset.sum_nonneg hterm0
    linarith
  have hleF : convexHull ℝ (normalFace A u) ⊆ {x | v ⬝ᵥ x ≤ M} :=
    convexHull_min (fun a ha => hmaxv a ha) (convex_dotProduct_le v M)
  have hMle : ∀ x ∈ normalFace (convexHull ℝ A) u, v ⬝ᵥ x ≤ M := fun x hx => hleF (hF ▸ hx)
  have hMex : ∃ x ∈ normalFace (convexHull ℝ A) u, v ⬝ᵥ x = M ∧
      ∀ y ∈ normalFace (convexHull ℝ A) u, v ⬝ᵥ y ≤ M :=
    ⟨xM, by rw [hF]; exact subset_convexHull ℝ (normalFace A u) hxM, rfl, hMle⟩
  -- the generators off the face
  have hgen : ∀ a ∈ s₂, (v + τ • u) ⬝ᵥ a < M + τ * h := by
    intro a ha
    have hpos : 0 < h - u ⬝ᵥ a := sub_pos.mpr (hA₂mem a ha)
    have hsum : |v ⬝ᵥ a - M| / (h - u ⬝ᵥ a) ≤
        ∑ b ∈ s₂, |v ⬝ᵥ b - M| / (h - u ⬝ᵥ b) :=
      Finset.single_le_sum hterm0 ha
    have hprod := mul_le_mul_of_nonneg_right hsum hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hprod
    have hle : v ⬝ᵥ a - M ≤ |v ⬝ᵥ a - M| := le_abs_self _
    rw [dotProduct_add_smul]
    have h3 : v ⬝ᵥ a - M < τ * (h - u ⬝ᵥ a) := by
      rw [hτdef, add_mul, one_mul]
      nlinarith
    have h4 := mul_sub τ h (u ⬝ᵥ a)
    linarith
  have hC : convexHull ℝ (A \ normalFace A u) ⊆ {x | (v + τ • u) ⬝ᵥ x < M + τ * h} := by
    refine convexHull_min ?_ (convex_dotProduct_lt _ _)
    intro a ha
    exact hgen a ((hs₂mem a).mpr ha)
  -- the hypothesis of `normalFace_normalFace` on the convex hull
  have hτ : ∀ x ∈ convexHull ℝ A, u ⬝ᵥ x < h → v ⬝ᵥ x - M < τ * (h - u ⬝ᵥ x) := by
    intro x hx hxh
    by_cases h2 : (A \ normalFace A u).Nonempty
    · have h1 : (normalFace A u).Nonempty := ⟨x₀, hx₀A₁⟩
      have hunion : A = normalFace A u ∪ (A \ normalFace A u) := by
        ext a
        by_cases ha : a ∈ A
        · by_cases hN : a ∈ normalFace A u
          · simp [ha, hN]
          · simp [ha, hN]
        · have haN : a ∉ normalFace A u := fun hca => ha (normalFace_subset A u hca)
          simp [ha, haN]
      rw [hunion, convexHull_union h1 h2] at hx
      obtain ⟨y₁, hy₁, y₂, hy₂, s, t, hs, ht, hst, rfl⟩ := mem_convexJoin.mp hx
      have hy₁h : u ⬝ᵥ y₁ = h :=
        (convexHull_min hA₁mem (convex_dotProduct_eq u h)) hy₁
      have hy₁v : v ⬝ᵥ y₁ ≤ M := hleF hy₁
      have hy₂C : (v + τ • u) ⬝ᵥ y₂ < M + τ * h := hC hy₂
      have ht0 : t ≠ 0 := by
        intro ht0
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hy₁h, ht0, smul_eq_mul, smul_eq_mul,
          zero_mul, add_zero] at hxh
        rw [show s = 1 by linarith [hst], one_mul] at hxh
        exact (lt_irrefl h hxh).elim
      have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hy₁' : (v + τ • u) ⬝ᵥ y₁ = v ⬝ᵥ y₁ + τ * h := by
        rw [dotProduct_add_smul, hy₁h]
      have hlin : (v + τ • u) ⬝ᵥ (s • y₁ + t • y₂) =
          s * ((v + τ • u) ⬝ᵥ y₁) + t * ((v + τ • u) ⬝ᵥ y₂) := by
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hc1 : s * ((v + τ • u) ⬝ᵥ y₁) ≤ s * (M + τ * h) :=
        mul_le_mul_of_nonneg_left (by rw [hy₁']; linarith) hs
      have hc2 : t * ((v + τ • u) ⬝ᵥ y₂) < t * (M + τ * h) :=
        mul_lt_mul_of_pos_left hy₂C htpos
      have h6 : (s + t) * (M + τ * h) = M + τ * h := by rw [hst, one_mul]
      have hfinal : (v + τ • u) ⬝ᵥ (s • y₁ + t • y₂) < M + τ * h := by
        rw [hlin]; linarith
      rw [dotProduct_add_smul] at hfinal
      have h5 := mul_sub τ h (u ⬝ᵥ (s • y₁ + t • y₂))
      nlinarith
    · have hA₂e : A \ normalFace A u = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro a ha
        exact h2 ⟨a, ha⟩
      have hsub : convexHull ℝ A ⊆ {x | u ⬝ᵥ x = h} := by
        refine convexHull_min ?_ (convex_dotProduct_eq u h)
        intro a ha
        have ha1 : a ∈ normalFace A u := by
          by_contra ha1
          have ha2 : a ∈ A \ normalFace A u := ⟨ha, ha1⟩
          rw [hA₂e] at ha2
          simp at ha2
        exact hA₁mem a ha1
      have h3 := hsub hx
      rw [h3] at hxh
      exact (lt_irrefl h hxh).elim
  exact ⟨τ, hτ0, fun τ' hτ' => normalFace_normalFace_of_le hτ' hFh hMex hτ⟩

/-- **Faces of strongly isomorphic polytopes in the same direction are strongly isomorphic**
([CP22, Lemma 6.5], without simplicity or the facet hypothesis). -/
theorem StronglyIsomorphic.face {K L : Set (ι → ℝ)} (hKL : StronglyIsomorphic K L)
    (hK : IsPolytope K) (hL : IsPolytope L) (u : ι → ℝ) :
    StronglyIsomorphic (normalFace K u) (normalFace L u) := by
  classical
  intro v hv
  by_cases hu : u = 0
  · subst u
    rw [normalFace_zero, normalFace_zero]
    exact hKL v hv
  obtain ⟨τK, -, hτK⟩ := exists_normalFace_normalFace_eq_normalFace hK u v
  obtain ⟨τL, -, hτL⟩ := exists_normalFace_normalFace_eq_normalFace hL u v
  have hK' : normalFace (normalFace K u) v = normalFace K (v + (max τK τL) • u) :=
    hτK _ (le_max_left _ _)
  have hL' : normalFace (normalFace L u) v = normalFace L (v + (max τK τL) • u) :=
    hτL _ (le_max_right _ _)
  by_cases hw : v + (max τK τL) • u = 0
  · have hK1 : normalFace K u = K := by
      apply Subset.antisymm (normalFace_subset K u)
      intro x hx
      have hx' : x ∈ normalFace (normalFace K u) v := by rw [hK', hw, normalFace_zero]; exact hx
      exact (normalFace_subset (normalFace K u) v) hx'
    have hL1 : normalFace L u = L := by
      apply Subset.antisymm (normalFace_subset L u)
      intro x hx
      have hx' : x ∈ normalFace (normalFace L u) v := by rw [hL', hw, normalFace_zero]; exact hx
      exact (normalFace_subset (normalFace L u) v) hx'
    have e1 : normalFace (normalFace K u) v = K := by rw [hK', hw, normalFace_zero]
    have e2 : normalFace (normalFace L u) v = L := by rw [hL', hw, normalFace_zero]
    rw [e1, e2]
    have h := hKL u hu
    rw [hK1, hL1] at h
    exact h
  · rw [hK', hL']
    exact hKL _ hw

end FaceOfFace

/-! ### Projections -/

section Projection

variable {m : ℕ}

/-- On the points of a set in a hyperplane `⟨u, x⟩ = c`, the functional `⟨u, ·⟩` is constant,
so it vanishes on the linear span of their differences. -/
theorem dotProduct_eq_zero_of_mem_vectorSpan {ι : Type*} [Fintype ι] {G : Set (ι → ℝ)}
    {u : ι → ℝ} {c : ℝ} (hGc : ∀ x ∈ G, u ⬝ᵥ x = c) : ∀ z ∈ vectorSpan ℝ G, u ⬝ᵥ z = 0 := by
  intro z hz
  rw [vectorSpan_def] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨p, hp, q, hq, rfl⟩ := hx
      show u ⬝ᵥ (p -ᵥ q) = 0
      rw [vsub_eq_sub, dotProduct_sub, hGc p hp, hGc q hq, sub_self]
  | zero => rw [dotProduct_zero]
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

/-- **The projection that deletes the coordinate `j` maps faces to faces**: for any `F` and
`w`, `F(π_j F, w) = π_j F(F, w′)` where `w′` is `w` with a zero inserted at `j`. The inserted
coordinate gets weight `0`, so `⟨w′, x⟩ = ⟨w, π_j x⟩` for every `x`. -/
theorem normalFace_removeNth_image (j : Fin (m + 1)) (F : Set (Fin (m + 1) → ℝ)) (w : Fin m → ℝ) :
    normalFace (Fin.removeNth j '' F) w =
      Fin.removeNth j '' normalFace F (Fin.insertNth j (0 : ℝ) w) := by
  have hdot : ∀ x : Fin (m + 1) → ℝ, (Fin.insertNth j (0 : ℝ) w : Fin (m + 1) → ℝ) ⬝ᵥ x =
      w ⬝ᵥ Fin.removeNth j x := by
    intro x
    have h := Fin.sum_univ_succAbove
      (fun i : Fin (m + 1) => (@Fin.insertNth m (fun _ => ℝ) j 0 w i) * x i) j
    rw [dotProduct, dotProduct]
    rw [h]
    simp
    exact Finset.sum_congr rfl fun i _ => rfl
  ext y
  simp only [normalFace, Set.mem_image]
  constructor
  · rintro ⟨⟨x, hx, hxy⟩, hmax⟩
    subst hxy
    exact ⟨x, ⟨hx, fun z hz => by rw [hdot, hdot]; exact hmax (Fin.removeNth j z) ⟨z, hz, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hmax⟩, hxy⟩
    subst hxy
    refine ⟨⟨x, hx, rfl⟩, fun z hz => ?_⟩
    obtain ⟨z', hz', rfl⟩ := hz
    rw [← hdot, ← hdot]
    exact hmax z' hz'

/-- **`pyramidMap u j` is injective when `u_j ≠ 0`**: the pair `(⟨u, x⟩, π_j x)` determines
`x`. -/
theorem injective_pyramidMap {u : Fin (m + 1) → ℝ} {j : Fin (m + 1)} (hj : u j ≠ 0) :
    Function.Injective (pyramidMap u j) := by
  have hker : LinearMap.ker (pyramidMap u j) = ⊥ :=
    (LinearMap.isUnit_iff_ker_eq_bot _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (det_pyramidMap_ne_zero hj)))
  intro x y hxy
  have h : x - y ∈ LinearMap.ker (pyramidMap u j) := by
    rw [LinearMap.mem_ker, map_sub, hxy, sub_self]
  rw [hker, Submodule.mem_bot] at h
  exact sub_eq_zero.mp h

/-- **A projection keeps the dimension of the affine hull of a set in a hyperplane.** If `G` is
nonempty and lies in `⟨u, x⟩ = c` and `u_j ≠ 0`, then the projection `π_j` deleting the
coordinate `j` satisfies `dim aff′(π_j G) = dim aff′ G`. -/
theorem finrank_vectorSpan_removeNth_image {j : Fin (m + 1)} {u : Fin (m + 1) → ℝ}
    (hj : u j ≠ 0) {G : Set (Fin (m + 1) → ℝ)} (_hG : G.Nonempty) {c : ℝ}
    (hGc : ∀ x ∈ G, u ⬝ᵥ x = c) :
    Module.finrank ℝ (vectorSpan ℝ (Fin.removeNth j '' G)) =
      Module.finrank ℝ (vectorSpan ℝ G) := by
  classical
  set f : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) := LinearMap.funLeft ℝ ℝ j.succAbove
  have hzero := dotProduct_eq_zero_of_mem_vectorSpan hGc
  have himg : Fin.removeNth j '' G = f '' G := rfl
  have hmap : vectorSpan ℝ (Fin.removeNth j '' G) = Submodule.map f (vectorSpan ℝ G) := by
    have h := AffineMap.map_vectorSpan (k := ℝ) f.toAffineMap (s := G)
    rw [LinearMap.coe_toAffineMap] at h
    rw [himg]
    exact h.symm
  have hrange : LinearMap.range (f ∘ₗ (vectorSpan ℝ G).subtype) =
      Submodule.map f (vectorSpan ℝ G) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hinj : Function.Injective (f ∘ₗ (vectorSpan ℝ G).subtype) := by
    intro x y hxy
    have hz : f ((x : Fin (m + 1) → ℝ) - (y : Fin (m + 1) → ℝ)) = 0 := by
      rw [map_sub, sub_eq_zero]
      simpa using hxy
    have huz : u ⬝ᵥ ((x : Fin (m + 1) → ℝ) - (y : Fin (m + 1) → ℝ)) = 0 :=
      hzero _ (sub_mem x.2 y.2)
    have hz' : Fin.removeNth j ((x : Fin (m + 1) → ℝ) - (y : Fin (m + 1) → ℝ)) = 0 := hz
    have h0 : (x : Fin (m + 1) → ℝ) - (y : Fin (m + 1) → ℝ) = 0 := by
      apply injective_pyramidMap hj
      simp [pyramidMap_apply, huz, hz']
      rfl
    exact Subtype.ext (sub_eq_zero.mp h0)
  rw [hmap, ← hrange]
  exact LinearMap.finrank_range_of_inj hinj

/-- **The projected faces of strongly isomorphic polytopes are strongly isomorphic.** -/
theorem StronglyIsomorphic.removeNth_image {K L : Set (Fin (m + 1) → ℝ)}
    (hKL : StronglyIsomorphic K L) (hK : IsPolytope K) (hL : IsPolytope L) (u : Fin (m + 1) → ℝ)
    {j : Fin (m + 1)} (hj : u j ≠ 0) :
    StronglyIsomorphic (Fin.removeNth j '' normalFace K u)
      (Fin.removeNth j '' normalFace L u) := by
  classical
  intro w hw
  have hw' : (Fin.insertNth j (0 : ℝ) w : Fin (m + 1) → ℝ) ≠ 0 := by
    intro h0
    have hw0 : w = Fin.removeNth j ((Fin.insertNth j (0 : ℝ) w : Fin (m + 1) → ℝ)) := by
      simp
    rw [h0] at hw0
    have hz : (Fin.removeNth j (0 : Fin (m + 1) → ℝ) : Fin m → ℝ) = 0 := rfl
    rw [hz] at hw0
    exact hw hw0
  obtain ⟨xK, hxK⟩ := normalFace_nonempty hK.isConvexBody.2.1 hK.isConvexBody.1 u
  obtain ⟨xL, hxL⟩ := normalFace_nonempty hL.isConvexBody.2.1 hL.isConvexBody.1 u
  obtain ⟨yK, hyK⟩ :=
    normalFace_nonempty (isCompact_normalFace hK.isConvexBody.2.1 u) ⟨xK, hxK⟩
      ((Fin.insertNth j (0 : ℝ) w : Fin (m + 1) → ℝ))
  obtain ⟨yL, hyL⟩ :=
    normalFace_nonempty (isCompact_normalFace hL.isConvexBody.2.1 u) ⟨xL, hxL⟩
      ((Fin.insertNth j (0 : ℝ) w : Fin (m + 1) → ℝ))
  have hsubK : normalFace (normalFace K u) ((Fin.insertNth j (0 : ℝ) w : Fin (m + 1) → ℝ)) ⊆
      normalFace K u := normalFace_subset (normalFace K u) _
  have hsubL : normalFace (normalFace L u) ((Fin.insertNth j (0 : ℝ) w : Fin (m + 1) → ℝ)) ⊆
      normalFace L u := normalFace_subset (normalFace L u) _
  rw [normalFace_removeNth_image, normalFace_removeNth_image,
    finrank_vectorSpan_removeNth_image hj ⟨yK, hyK⟩ (fun z hz =>
      dotProduct_eq_of_mem_normalFace (hsubK hz) hxK),
    finrank_vectorSpan_removeNth_image hj ⟨yL, hyL⟩ (fun z hz =>
      dotProduct_eq_of_mem_normalFace (hsubL hz) hxL)]
  exact hKL.face hK hL u ((Fin.insertNth j (0 : ℝ) w : Fin (m + 1) → ℝ)) hw'

/-- The dimension of the affine hull of a face is kept by the projection of
`finrank_vectorSpan_removeNth_image`. -/
theorem finrank_vectorSpan_removeNth_image_normalFace {m : ℕ} {K : Set (Fin (m + 1) → ℝ)}
    (hK : IsCompact K) (hne : K.Nonempty) (u : Fin (m + 1) → ℝ) {j : Fin (m + 1)} (hj : u j ≠ 0) :
    Module.finrank ℝ (vectorSpan ℝ (Fin.removeNth j '' normalFace K u)) =
      Module.finrank ℝ (vectorSpan ℝ (normalFace K u)) := by
  obtain ⟨x, hx⟩ := normalFace_nonempty hK hne u
  exact finrank_vectorSpan_removeNth_image hj ⟨x, hx⟩
    (fun z hz => dotProduct_eq_of_mem_normalFace hz hx)

end Projection

/-! ### Interiors, dimensions and facets -/

section Facets

/-- **A nonempty convex set has a nonempty interior if and only if its affine hull is the whole
space**: `dim aff′ K = dim E`. -/
theorem interior_nonempty_iff_finrank_vectorSpan {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : Convex ℝ K) (hne : K.Nonempty) :
    (interior K).Nonempty ↔ Module.finrank ℝ (vectorSpan ℝ K) = Module.finrank ℝ E := by
  rw [hK.interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hne]
  constructor
  · intro h; rw [h]; simp
  · exact Submodule.eq_top_of_finrank_eq

/-- **The dimension of `ℝⁿ`.** -/
theorem finrank_fin_fun (n : ℕ) : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ (n := n)

/-- **A nonempty convex set in `ℝⁿ` has a nonempty interior if and only if its affine hull is
`ℝⁿ`.** -/
theorem interior_nonempty_iff_finrank_vectorSpan_fin {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : Convex ℝ K) (hne : K.Nonempty) :
    (interior K).Nonempty ↔ Module.finrank ℝ (vectorSpan ℝ K) = n := by
  rw [interior_nonempty_iff_finrank_vectorSpan hK hne, finrank_fin_fun]

/-- **A polytope whose affine hull is `ℝⁿ` has a nonempty interior.** -/
theorem interior_nonempty_of_finrank_vectorSpan {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsPolytope K)
    (h : Module.finrank ℝ (vectorSpan ℝ K) = n) : (interior K).Nonempty :=
  (interior_nonempty_iff_finrank_vectorSpan_fin hK.isConvexBody.2.2 hK.isConvexBody.1).mpr h

/-- **A nonempty convex set with nonempty interior spans the whole space.** -/
theorem span_eq_top_of_interior_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : Convex ℝ K) (hne : K.Nonempty)
    (h : (interior K).Nonempty) : Submodule.span ℝ K = ⊤ := by
  have hv : vectorSpan ℝ K = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((interior_nonempty_iff_finrank_vectorSpan hK hne).mp h)
  rw [eq_top_iff, ← hv, vectorSpan_def, Submodule.span_le]
  rintro z ⟨x, hx, y, hy, rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)

/-- **A polytope of positive volume has a nonempty interior.** A polytope whose affine hull is
a proper affine subspace lies in it and has volume `0`. -/
theorem interior_nonempty_of_volume_pos {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsPolytope K)
    (hpos : 0 < volume K) : (interior K).Nonempty := by
  by_contra hne
  have h1 : affineSpan ℝ K ≠ ⊤ := fun h =>
    hne ((hK.isConvexBody.2.2.interior_nonempty_iff_affineSpan_eq_top).mpr h)
  exact hpos.ne' (measure_mono_null (subset_affineSpan ℝ K)
    (Measure.addHaar_affineSubspace volume _ h1))

/-- **A face of a compact convex set for a nonzero direction lies in a hyperplane**: the
dimension of its affine hull is at most `n − 1`. -/
theorem finrank_vectorSpan_normalFace_le {n : ℕ} {K : Set (Fin n → ℝ)} (hKc : Convex ℝ K)
    (hK : IsCompact K) (hne : K.Nonempty) {u : Fin n → ℝ} (hu : u ≠ 0) :
    Module.finrank ℝ (vectorSpan ℝ (normalFace K u)) ≤ n - 1 := by
  cases n with
  | zero => exact (hu (Subsingleton.elim _ _)).elim
  | succ m =>
    obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), u j ≠ 0 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
      exact ⟨j, by simpa using hj⟩
    obtain ⟨x, hx⟩ := normalFace_nonempty hK hne u
    rw [← finrank_vectorSpan_removeNth_image hj ⟨x, hx⟩ (fun z hz =>
      dotProduct_eq_of_mem_normalFace hz hx)]
    calc Module.finrank ℝ (vectorSpan ℝ (Fin.removeNth j '' normalFace K u)) ≤
          Module.finrank ℝ (Fin m → ℝ) := Submodule.finrank_le _
      _ = m := finrank_fin_fun m
      _ = m + 1 - 1 := Nat.succ_sub_one m

/-- **The linear span of a set is at most one dimension larger than its affine hull.** -/
theorem finrank_span_le_finrank_vectorSpan_add_one {ι : Type*} [Fintype ι] {F : Set (ι → ℝ)} :
    Module.finrank ℝ (Submodule.span ℝ F) ≤ Module.finrank ℝ (vectorSpan ℝ F) + 1 := by
  have hle : Submodule.span ℝ F ≤ vectorSpan ℝ (insert (0 : ι → ℝ) F) := by
    rw [Submodule.span_le]
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      exact Submodule.zero_mem _
    · have h : x -ᵥ (0 : ι → ℝ) ∈ insert (0 : ι → ℝ) F -ᵥ insert (0 : ι → ℝ) F :=
        Set.vsub_mem_vsub (Set.mem_insert_of_mem _ hx) (Set.mem_insert _ _)
      rw [vsub_eq_sub, sub_zero] at h
      rw [vectorSpan_def]
      exact Submodule.subset_span h
  calc Module.finrank ℝ (Submodule.span ℝ F) ≤
        Module.finrank ℝ (vectorSpan ℝ (insert (0 : ι → ℝ) F)) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ (vectorSpan ℝ F) + 1 := finrank_vectorSpan_insert_le_set ℝ F 0

/-- **A pyramid is contained in the linear span of its base.** -/
theorem pyramid_subset_span {E : Type*} [AddCommGroup E] [Module ℝ E] {F : Set E} :
    pyramid F ⊆ (Submodule.span ℝ F : Set E) := by
  intro y hy
  obtain ⟨t, x, ht, hx, rfl⟩ := hy
  exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

/-- **A polytope with `0` in its interior has a facet**: a face `F(K, u)`, `u ≠ 0`, whose affine
hull has dimension `n − 1`. The proof is that of [CP22, Lemma 6.7]: `K` is the union of the
pyramids over its faces, with disjoint interiors, so its volume is the sum of their volumes. If
every face had an affine hull of dimension at most `n − 2`, every pyramid would lie in a proper
linear subspace and have volume `0`, whereas `0 ∈ int K` gives `vol K > 0`. -/
theorem exists_facet_of_mem_interior {n : ℕ} {K : Set (Fin n → ℝ)} (hn : 1 ≤ n) (hK : IsPolytope K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) :
    ∃ u : Fin n → ℝ, u ≠ 0 ∧ Module.finrank ℝ (vectorSpan ℝ (normalFace K u)) = n - 1 := by
  classical
  have hKc : Convex ℝ K := hK.isConvexBody.2.2
  have hKcmp : IsCompact K := hK.isConvexBody.2.1
  have hneK : K.Nonempty := hK.isConvexBody.1
  -- `0` is not on a face with a nonzero normal
  have hface_ne : ∀ u : Fin n → ℝ, u ≠ 0 → normalFace K u ≠ K := by
    intro u hu h
    have hf : (0 : Fin n → ℝ) ∈ normalFace K u := by rw [h]; exact interior_subset h0
    have hpos := dotProduct_pos_of_mem_normalFace h0 hu hf
    rw [dotProduct_zero] at hpos
    exact (lt_irrefl _ hpos).elim
  -- one nonzero direction per face
  set S : Set (Set (Fin n → ℝ)) := {F | F ∈ range (normalFace K) ∧ F ≠ K}
  have hset : S.Finite :=
    (finite_range_normalFace hK).subset (by rintro F ⟨h1, -⟩; exact h1)
  have hex : ∀ F : Set (Fin n → ℝ), ∃ u : Fin n → ℝ, F ∈ S → u ≠ 0 ∧ normalFace K u = F := by
    intro F
    by_cases hFS : F ∈ S
    · obtain ⟨⟨u, rfl⟩, hFK⟩ := hFS
      exact ⟨u, fun _ => ⟨fun u0 => hFK (u0 ▸ normalFace_zero K), rfl⟩⟩
    · exact ⟨0, fun h => absurd h hFS⟩
  choose g hg using hex
  by_contra hcon
  push Not at hcon
  -- every pyramid has volume `0`
  have hvol0 : ∀ v ∈ hset.toFinset.image g, volume (pyramid (normalFace K v)) = 0 := by
    intro v hv
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hv
    have hFS : F ∈ S := (Set.Finite.mem_toFinset hset).mp hF
    obtain ⟨-, hgf⟩ := hg F hFS
    have hle := finrank_vectorSpan_normalFace_le hKc hKcmp hneK (hg F hFS).1
    have hne : Submodule.span ℝ (normalFace K (g F)) ≠ ⊤ := by
      intro htop
      have h1 := finrank_span_le_finrank_vectorSpan_add_one (ι := Fin n)
        (F := normalFace K (g F))
      have h2 := hcon (g F) (hg F hFS).1
      rw [htop, finrank_top, finrank_fin_fun n] at h1
      omega
    exact measure_mono_null (pyramid_subset_span) (Measure.addHaar_submodule volume _ hne)
  -- the sum over the faces
  have hU : ∀ v ∈ hset.toFinset.image g, v ≠ 0 := by
    intro v hv
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hv
    exact (hg F ((Set.Finite.mem_toFinset hset).mp hF)).1
  have hcov : ∀ v : Fin n → ℝ, v ≠ 0 →
      ∃ u ∈ hset.toFinset.image g, normalFace K v = normalFace K u := by
    intro v hv
    have hFS : normalFace K v ∈ S := ⟨⟨v, rfl⟩, hface_ne v hv⟩
    have hFin : normalFace K v ∈ hset.toFinset := (Set.Finite.mem_toFinset hset).mpr hFS
    exact ⟨g (normalFace K v), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨normalFace K v, hFin, rfl⟩), (hg _ hFS).2.symm⟩
  have hinj : Set.InjOn (normalFace K) (hset.toFinset.image g) := by
    intro u hu u' hu' h
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨F', hF', rfl⟩ := Finset.mem_image.mp hu'
    have e1 : normalFace K (g F) = F := (hg F ((Set.Finite.mem_toFinset hset).mp hF)).2
    have e2 : normalFace K (g F') = F' := (hg F' ((Set.Finite.mem_toFinset hset).mp hF')).2
    rw [e1, e2] at h
    rw [h]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpos : 0 < volume K :=
    Measure.measure_pos_of_nonempty_interior volume ⟨0, h0⟩
  rw [volume_eq_sum_volume_pyramid hKcmp hKc h0 (hset.toFinset.image g) hU hcov hinj,
    Finset.sum_eq_zero hvol0] at hpos
  exact (lt_irrefl _ hpos).elim

/-- **A facet of a polytope with `0` in its interior has a projection with nonempty interior**:
for some `j` with `u_j ≠ 0`, the projection `π_j` that deletes the coordinate `j` maps the facet
to a polytope in `ℝⁿ⁻¹` with nonempty interior. -/
theorem exists_facet_removeNth_image_of_mem_interior {m : ℕ} {K : Set (Fin (m + 1) → ℝ)}
    (hK : IsPolytope K) (h0 : (0 : Fin (m + 1) → ℝ) ∈ interior K) :
    ∃ (u : Fin (m + 1) → ℝ) (j : Fin (m + 1)), u ≠ 0 ∧ u j ≠ 0 ∧
      (interior (Fin.removeNth j '' normalFace K u)).Nonempty := by
  classical
  obtain ⟨u, hu, hdim⟩ :=
    exists_facet_of_mem_interior (Nat.succ_pos m) hK h0
  obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1), u j ≠ 0 := Function.ne_iff.mp hu
  have hpoly : IsPolytope (Fin.removeNth j '' normalFace K u) := by
    have h : Fin.removeNth j '' normalFace K u =
        (LinearMap.funLeft ℝ ℝ j.succAbove) '' normalFace K u := rfl
    rw [h]
    exact (isPolytope_normalFace hK u).image _
  have hfr : Module.finrank ℝ (vectorSpan ℝ (Fin.removeNth j '' normalFace K u)) = m := by
    rw [finrank_vectorSpan_removeNth_image_normalFace hK.isConvexBody.2.1 hK.isConvexBody.1 u hj]
    simpa using hdim
  exact ⟨u, j, hu, hj, interior_nonempty_of_finrank_vectorSpan hpoly hfr⟩

/-- The projection of a facet of a polytope is an `m`-dimensional polytope: a polytope in `ℝᵐ`
with nonempty interior. -/
theorem interior_removeNth_image_normalFace_nonempty {m : ℕ} {K : Set (Fin (m + 1) → ℝ)}
    (hK : IsPolytope K) {u : Fin (m + 1) → ℝ}
    (hu : Module.finrank ℝ (vectorSpan ℝ (normalFace K u)) = m)
    {j : Fin (m + 1)} (hj : u j ≠ 0) :
    (interior (Fin.removeNth j '' normalFace K u)).Nonempty := by
  have hpoly : IsPolytope (Fin.removeNth j '' normalFace K u) := by
    have h : Fin.removeNth j '' normalFace K u =
        (LinearMap.funLeft ℝ ℝ j.succAbove) '' normalFace K u := rfl
    rw [h]
    exact (isPolytope_normalFace hK u).image _
  have h := finrank_vectorSpan_removeNth_image_normalFace hK.isConvexBody.2.1 hK.isConvexBody.1 u hj
  rw [hu] at h
  exact interior_nonempty_of_finrank_vectorSpan hpoly h

/-- **[CP22, Lemma 6.5]** (cf. [Sch14, Lemma 2.4.10]), without the simplicity: facets of
strongly isomorphic `(m + 1)`-dimensional polytopes in the same normal direction are strongly
isomorphic `m`-dimensional polytopes once projected to `ℝᵐ`. -/
theorem StronglyIsomorphic.facet_removeNth_image {m : ℕ} {K L : Set (Fin (m + 1) → ℝ)}
    (hKL : StronglyIsomorphic K L) (hK : IsPolytope K) (hL : IsPolytope L)
    (hK0 : (interior K).Nonempty) {u : Fin (m + 1) → ℝ}
    (hu : Module.finrank ℝ (vectorSpan ℝ (normalFace K u)) = m) {j : Fin (m + 1)}
    (hj : u j ≠ 0) :
    StronglyIsomorphic (Fin.removeNth j '' normalFace K u)
      (Fin.removeNth j '' normalFace L u) ∧
      (interior (Fin.removeNth j '' normalFace K u)).Nonempty ∧
      (interior (Fin.removeNth j '' normalFace L u)).Nonempty := by
  have hu0 : u ≠ 0 := by
    intro u0
    subst u0
    rw [normalFace_zero] at hu
    rw [(interior_nonempty_iff_finrank_vectorSpan_fin hK.isConvexBody.2.2
      hK.isConvexBody.1).mp hK0] at hu
    omega
  have hLdim : Module.finrank ℝ (vectorSpan ℝ (normalFace L u)) = m := by
    rw [← hKL u hu0]; exact hu
  exact ⟨hKL.removeNth_image hK hL u hj,
    interior_removeNth_image_normalFace_nonempty hK hu hj,
    interior_removeNth_image_normalFace_nonempty hL hLdim hj⟩

end Facets

end PosetSharedMiddle
