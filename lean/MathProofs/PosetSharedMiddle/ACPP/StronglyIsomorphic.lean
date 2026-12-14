import MathProofs.PosetSharedMiddle.ACPP.AlexandrovFenchel
import MathProofs.PosetSharedMiddle.ACPP.Subdivision
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The Alexandrov–Fenchel inequality for two strongly isomorphic polytopes (hypothesis)

`AlexandrovFenchelStronglyIsomorphic` is the Alexandrov–Fenchel inequality for two polytopes
`K`, `L ⊂ ℝⁿ` with nonempty interior that are strongly isomorphic: if
`vol(aK + bL) = ∑_{i=0}^{n} C(n, i) a^{n-i} b^i V_i` for all `a, b > 0`, then
`V_{i-1} V_{i+1} ≤ V_i²` for `1 ≤ i ≤ n - 1`. Mathlib has neither mixed volumes nor the
Alexandrov–Fenchel inequality, so it is an explicit hypothesis. Its inequalities for `i = 1` and
`i = n - 1` are proved for any two convex bodies with nonempty interior, from the
Brunn–Minkowski inequality (`MinkowskiQuadratic.lean`); the rest is
`AlexandrovFenchelStronglyIsomorphicInner` there.

It is a special case of `AlexandrovFenchelTwoBodies` (`AlexandrovFenchel.lean`):
`alexandrovFenchelStronglyIsomorphic_of_twoBodies`. It asks for less in two ways: the two
bodies are strongly isomorphic polytopes with nonempty interior, not arbitrary convex bodies;
and the existence of the coefficients `V_i` (Minkowski's theorem) is not asserted, only their
inequality when they exist. For polytopes they exist: Minkowski's theorem for two polytopes is
proved in `MixedVolume.lean` (`minkowski_volume_smul_add_smul`), and the `V_i` are the mixed
volumes there. Like `AlexandrovFenchelTwoBodies` it is stated in
`ℝⁿ = Fin n → ℝ`; `AlexandrovFenchelStronglyIsomorphic.of_fintype` transports it to `ι → ℝ` for
a finite type `ι`, along a relabelling of coordinates.

## Sources

[CP22] S. H. Chan, I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1:
Theorems 6.1, 6.2 as quoted in `AlexandrovFenchel.lean`; and §6.2: "A convex polytope `P ⊂ W` is
called `m`-dimensional if it has nonempty interior." "Denote by `F(P, u)` the face of the
polytope `P` with normal direction `u ∈ S^{n−1}`. We say that polytopes `P, P′ ⊂ W` are
strongly isomorphic if `dim F(P, u) = dim F(P′, u)` for all `u ∈ S^{n−1} ∩ W`."
"**Lemma 6.18** (cf. [Sch14, Lemma 2.4.12]). Let `P, Q ∈ ℝⁿ` be convex polytopes, and suppose
we have `λ, λ′, µ, µ′ > 0`. Then polytopes `λP + µQ` and `λ′P + µ′Q` are strongly isomorphic."
Before Lemma 6.18: "Being strongly isomorphic is an equivalence relation on polytopes in `W`, and
the equivalence classes of this relation are called a-types."
Its proof of Theorem 6.2 first obtains (AF) for "arbitrary simple strongly isomorphic
polytopes" (by its Theorem 6.15), then for "general simple convex polytopes" by Lemma 6.18 and
a limit ("We omit the details."), then for convex bodies by approximation.

[SvH22] Y. Shenfeld, R. van Handel, *The extremals of the Alexandrov–Fenchel inequality for
convex polytopes*, arXiv:2011.04059v2, §2.1.1: "A (convex) polytope is the convex hull of a
finite number of points." "`h_K(u) := sup_{y∈K} ⟨y, u⟩`." "For any vector `u ∈ ℝⁿ`, let
`F(K, u) := {x ∈ K : ⟨u, x⟩ = h_K(u)}` (2.2) be the unique face of `K` with outer normal
direction `u`."

[SvH19] Y. Shenfeld, R. van Handel, *Mixed volumes and the Bochner method*,
arXiv:1811.08710v4, §5: "we will call polytopes `P₁, …, Pₙ` strongly isomorphic if
`dim F(P₁, u) = dim F(P₂, u) = ⋯ = dim F(Pₙ, u)` for all `u ∈ S^{n−1}`." "a polytope `P` in
`ℝⁿ` is called simple if it has nonempty interior and each vertex is contained in exactly `n`
facets." Its Theorem 5.2 is the Alexandrov–Fenchel inequality for simple strongly isomorphic
polytopes.

[vHYZ] R. van Handel, A. Yan, X. Zeng, *The extremals of the Kahn–Saks inequality*,
arXiv:2309.13434v2, §4: "we denote by `aff′ K` the centered affine hull of a set `K`, that is,
`aff′ K := span(K − K)`. In particular, note that `aff′(K + L) = aff′ K + aff′ L` and that
`dim K = dim(aff′ K)` for any convex bodies `K, L`."

## In Lean

* `normalFace K u` is `F(K, u)`, as the set of points of `K` where `⟨u, ·⟩` is largest; for
  compact `K` this is (2.2) of [SvH22] (`normalFace_eq_sSup`). It does not change when `u` is
  scaled by `r > 0` (`normalFace_smul`), so `StronglyIsomorphic` quantifies over `u ≠ 0`
  rather than over unit vectors.
* `dim F` is `Module.finrank ℝ (vectorSpan ℝ F)`: Mathlib's `vectorSpan ℝ F` is
  `span(F − F) = aff′ F`. The faces of a polytope are nonempty (`normalFace_nonempty`), so
  the value this gives the empty set never enters.
* `IsPolytope K`: `K` is the convex hull of a finite nonempty set.
* `stronglyIsomorphic_smul_add_smul` is [CP22, Lemma 6.18], for any two sets `K`, `L`; it
  rests on `F(aK + bL, u) = a F(K, u) + b F(L, u)` (`normalFace_smul_add_smul`) and
  `aff′(aK + bL) = aff′ K + aff′ L` (`vectorSpan_smul_add_smul`).
-/

namespace PosetSharedMiddle

open MeasureTheory Set Finset
open scoped Pointwise

section Span

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `aff′(a s + b t) = aff′ s + aff′ t` for nonempty `s`, `t` and `a, b ≠ 0` ([vHYZ, §4] for
`a = b = 1`). -/
theorem vectorSpan_smul_add_smul {s t : Set E} (hs : s.Nonempty) (ht : t.Nonempty) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    vectorSpan ℝ (a • s + b • t) = vectorSpan ℝ s ⊔ vectorSpan ℝ t := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩, _,
      ⟨_, ⟨p', hp', rfl⟩, _, ⟨q', hq', rfl⟩, rfl⟩, rfl⟩
    have h : a • p + b • q -ᵥ (a • p' + b • q') = a • (p -ᵥ p') + b • (q -ᵥ q') := by
      simp only [vsub_eq_sub, smul_sub]
      abel
    dsimp only
    rw [SetLike.mem_coe, h]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hp hp'))
      (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hq hq'))
  · obtain ⟨p₀, hp₀⟩ := hs
    obtain ⟨q₀, hq₀⟩ := ht
    refine sup_le ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨p, hp, p', hp', rfl⟩
      have h : p -ᵥ p' = a⁻¹ • ((a • p + b • q₀) -ᵥ (a • p' + b • q₀)) := by
        simp only [vsub_eq_sub, add_sub_add_right_eq_sub, ← smul_sub, smul_smul,
          inv_mul_cancel₀ ha, one_smul]
      dsimp only
      rw [SetLike.mem_coe, h]
      exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ
        ⟨a • p, ⟨p, hp, rfl⟩, b • q₀, ⟨q₀, hq₀, rfl⟩, rfl⟩
        ⟨a • p', ⟨p', hp', rfl⟩, b • q₀, ⟨q₀, hq₀, rfl⟩, rfl⟩)
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨q, hq, q', hq', rfl⟩
      have h : q -ᵥ q' = b⁻¹ • ((a • p₀ + b • q) -ᵥ (a • p₀ + b • q')) := by
        simp only [vsub_eq_sub, add_sub_add_left_eq_sub, ← smul_sub, smul_smul,
          inv_mul_cancel₀ hb, one_smul]
      dsimp only
      rw [SetLike.mem_coe, h]
      exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ
        ⟨a • p₀, ⟨p₀, hp₀, rfl⟩, b • q, ⟨q, hq, rfl⟩, rfl⟩
        ⟨a • p₀, ⟨p₀, hp₀, rfl⟩, b • q', ⟨q', hq', rfl⟩, rfl⟩)

end Span

section Faces

variable {ι : Type*} [Fintype ι]

/-- The face of `K` with outer normal direction `u`: the points of `K` at which `⟨u, ·⟩` is
largest. For compact `K` this is `F(K, u) = {x ∈ K : ⟨u, x⟩ = h_K(u)}` of [SvH22, (2.2)]
(`normalFace_eq_sSup`). -/
def normalFace (K : Set (ι → ℝ)) (u : ι → ℝ) : Set (ι → ℝ) :=
  {x | x ∈ K ∧ ∀ y ∈ K, u ⬝ᵥ y ≤ u ⬝ᵥ x}

/-- For compact `K`, `normalFace K u` is `{x ∈ K : ⟨u, x⟩ = h_K(u)}` with
`h_K(u) = sup_{y ∈ K} ⟨y, u⟩` ([SvH22, (2.2)]). -/
theorem normalFace_eq_sSup {K : Set (ι → ℝ)} (hK : IsCompact K) (u : ι → ℝ) :
    normalFace K u = {x | x ∈ K ∧ u ⬝ᵥ x = sSup ((fun y => u ⬝ᵥ y) '' K)} := by
  have hc : Continuous fun y : ι → ℝ => u ⬝ᵥ y := by
    simp only [dotProduct]
    fun_prop
  have hbdd : BddAbove ((fun y => u ⬝ᵥ y) '' K) := (hK.image hc).bddAbove
  ext x
  constructor
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, le_antisymm (le_csSup hbdd ⟨x, hx, rfl⟩) (csSup_le ⟨_, x, hx, rfl⟩ ?_)⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax y hy
  · rintro ⟨hx, heq⟩
    exact ⟨hx, fun y hy => heq ▸ le_csSup hbdd ⟨y, hy, rfl⟩⟩

/-- The faces of a nonempty compact set are nonempty. -/
theorem normalFace_nonempty {K : Set (ι → ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (u : ι → ℝ) : (normalFace K u).Nonempty := by
  have hc : Continuous fun y : ι → ℝ => u ⬝ᵥ y := by
    simp only [dotProduct]
    fun_prop
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
  exact ⟨x, hx, fun y hy => isMaxOn_iff.mp hmax y hy⟩

/-- Scaling the direction by `r > 0` does not change the face. -/
theorem normalFace_smul (K : Set (ι → ℝ)) (u : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    normalFace K (r • u) = normalFace K u := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy => ?_⟩
    have := h y hy
    rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at this
    exact le_of_mul_le_mul_left this hr
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy => ?_⟩
    rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h y hy) hr.le

/-- `F(aK + bL, u) = a F(K, u) + b F(L, u)` for `a, b > 0`. -/
theorem normalFace_smul_add_smul (K L : Set (ι → ℝ)) (u : ι → ℝ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    normalFace (a • K + b • L) u = a • normalFace K u + b • normalFace L u := by
  ext z
  constructor
  · rintro ⟨⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩, hmax⟩
    refine ⟨a • k, ⟨k, ⟨hk, fun k' hk' => ?_⟩, rfl⟩, b • l, ⟨l, ⟨hl, fun l' hl' => ?_⟩, rfl⟩,
      rfl⟩
    · have h := hmax (a • k' + b • l) ⟨a • k', ⟨k', hk', rfl⟩, b • l, ⟨l, hl, rfl⟩, rfl⟩
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h
      exact le_of_mul_le_mul_left (by linarith) ha
    · have h := hmax (a • k + b • l') ⟨a • k, ⟨k, hk, rfl⟩, b • l', ⟨l', hl', rfl⟩, rfl⟩
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h
      exact le_of_mul_le_mul_left (by linarith) hb
  · rintro ⟨_, ⟨k, ⟨hk, hkmax⟩, rfl⟩, _, ⟨l, ⟨hl, hlmax⟩, rfl⟩, rfl⟩
    refine ⟨⟨a • k, ⟨k, hk, rfl⟩, b • l, ⟨l, hl, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨k', hk', rfl⟩, _, ⟨l', hl', rfl⟩, rfl⟩
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hkmax k' hk') ha.le
    have h2 := mul_le_mul_of_nonneg_left (hlmax l' hl') hb.le
    linarith

/-- `K` and `L` are strongly isomorphic: `dim F(K, u) = dim F(L, u)` for every direction
`u ≠ 0` ([SvH19, §5], [CP22, §6.2]), the dimension of a set being that of its centered affine
hull `aff′ F = span(F − F)` ([vHYZ, §4]), Mathlib's `vectorSpan ℝ F`. -/
def StronglyIsomorphic (K L : Set (ι → ℝ)) : Prop :=
  ∀ u : ι → ℝ, u ≠ 0 →
    Module.finrank ℝ (vectorSpan ℝ (normalFace K u)) =
      Module.finrank ℝ (vectorSpan ℝ (normalFace L u))

/-- Strong isomorphy is reflexive. -/
theorem StronglyIsomorphic.refl (K : Set (ι → ℝ)) : StronglyIsomorphic K K := fun _ _ => rfl

/-- Strong isomorphy is symmetric: "Being strongly isomorphic is an equivalence relation on
polytopes in `W`, and the equivalence classes of this relation are called a-types" ([CP22,
§6.2]). -/
theorem StronglyIsomorphic.symm {K L : Set (ι → ℝ)} (h : StronglyIsomorphic K L) :
    StronglyIsomorphic L K := fun u hu => (h u hu).symm

/-- Strong isomorphy is transitive ([CP22, §6.2]). -/
theorem StronglyIsomorphic.trans {K L M : Set (ι → ℝ)} (h : StronglyIsomorphic K L)
    (h' : StronglyIsomorphic L M) : StronglyIsomorphic K M := fun u hu => (h u hu).trans (h' u hu)

/-- **[CP22, Lemma 6.18]**: `aK + bL` and `a'K + b'L` are strongly isomorphic for
`a, b, a', b' > 0`. Here `K`, `L` are any sets. -/
theorem stronglyIsomorphic_smul_add_smul (K L : Set (ι → ℝ)) {a b a' b' : ℝ} (ha : 0 < a)
    (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') :
    StronglyIsomorphic (a • K + b • L) (a' • K + b' • L) := by
  intro u _
  rw [normalFace_smul_add_smul K L u ha hb, normalFace_smul_add_smul K L u ha' hb']
  rcases (normalFace K u).eq_empty_or_nonempty with hK | hK
  · rw [hK, Set.smul_set_empty, Set.smul_set_empty, Set.empty_add, Set.empty_add]
  rcases (normalFace L u).eq_empty_or_nonempty with hL | hL
  · rw [hL, Set.smul_set_empty, Set.smul_set_empty, Set.add_empty, Set.add_empty]
  rw [vectorSpan_smul_add_smul hK hL ha.ne' hb.ne', vectorSpan_smul_add_smul hK hL ha'.ne' hb'.ne']

/-- A (convex) polytope: the convex hull of a finite nonempty set of points ([SvH22, §2.1.1]). -/
def IsPolytope (K : Set (ι → ℝ)) : Prop :=
  ∃ A : Set (ι → ℝ), A.Finite ∧ A.Nonempty ∧ K = convexHull ℝ A

omit [Fintype ι] in
/-- A polytope is a convex body. -/
theorem IsPolytope.isConvexBody {K : Set (ι → ℝ)} (hK : IsPolytope K) : IsConvexBody K := by
  obtain ⟨A, hA, hne, rfl⟩ := hK
  exact ⟨hne.mono (subset_convexHull ℝ A), Set.Finite.isCompact_convexHull ℝ hA,
    convex_convexHull ℝ A⟩

omit [Fintype ι] in
/-- `aK + bL` is a polytope when `K` and `L` are. -/
theorem IsPolytope.smul_add_smul {K L : Set (ι → ℝ)} (hK : IsPolytope K) (hL : IsPolytope L)
    (a b : ℝ) : IsPolytope (a • K + b • L) := by
  obtain ⟨A, hA, hAne, rfl⟩ := hK
  obtain ⟨B, hB, hBne, rfl⟩ := hL
  exact ⟨a • A + b • B, hA.smul_set.add hB.smul_set, hAne.smul_set.add hBne.smul_set, by
    rw [convexHull_add, convexHull_smul a A, convexHull_smul b B]⟩

end Faces

section Relabel

/-! ### Relabelling coordinates -/

/-- A linear map takes Minkowski combinations to Minkowski combinations. -/
theorem image_smul_add_smul {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E']
    [Module ℝ E'] (F : E →ₗ[ℝ] E') (a b : ℝ) (K L : Set E) :
    F '' (a • K + b • L) = a • F '' K + b • F '' L := by
  ext g
  simp only [Set.mem_image, Set.mem_add, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨F k, ⟨k, hk, rfl⟩, rfl⟩, _, ⟨F l, ⟨l, hl, rfl⟩, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, _, ⟨_, ⟨l, hl, rfl⟩, rfl⟩, rfl⟩
    exact ⟨a • k + b • l, ⟨a • k, ⟨k, hk, rfl⟩, b • l, ⟨l, hl, rfl⟩, rfl⟩, by simp⟩

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- Relabelling the coordinates of `ℝ^ι` preserves volume. -/
theorem volume_image_funCongrLeft (e : ι' ≃ ι) (X : Set (ι → ℝ)) :
    volume (LinearEquiv.funCongrLeft ℝ ℝ e '' X) = volume X := by
  classical
  let φ : (ι → ℝ) ≃ᵐ (ι' → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm
  have hφF : ∀ g, φ g = LinearEquiv.funCongrLeft ℝ ℝ e g := by
    intro g
    funext i
    simp [φ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  have hφ : MeasurePreserving φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) e.symm
  have hX : LinearEquiv.funCongrLeft ℝ ℝ e '' X = φ '' X :=
    Set.image_congr fun g _ => (hφF g).symm
  rw [hX, MeasurableEquiv.image_eq_preimage_symm, hφ.symm.measure_preimage_equiv]

/-- Relabelling the coordinates of `ℝ^ι` preserves the dot product. -/
theorem dotProduct_funCongrLeft (e : ι' ≃ ι) (u g : ι → ℝ) :
    LinearEquiv.funCongrLeft ℝ ℝ e u ⬝ᵥ LinearEquiv.funCongrLeft ℝ ℝ e g = u ⬝ᵥ g := by
  simp only [dotProduct, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  exact e.sum_comp fun i => u i * g i

/-- A linear bijection `F` that preserves the dot product maps faces to faces: the face of
`F '' K` in direction `F u` is the image of the face of `K` in direction `u`. -/
theorem normalFace_image (F : (ι → ℝ) ≃ₗ[ℝ] (ι' → ℝ)) (hF : ∀ u g, F u ⬝ᵥ F g = u ⬝ᵥ g)
    (K : Set (ι → ℝ)) (u : ι → ℝ) : normalFace (F '' K) (F u) = F '' normalFace K u := by
  ext z
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hmax⟩
    refine ⟨k, ⟨hk, fun y hy => ?_⟩, rfl⟩
    have h := hmax (F y) ⟨y, hy, rfl⟩
    rwa [hF, hF] at h
  · rintro ⟨k, ⟨hk, hmax⟩, rfl⟩
    refine ⟨⟨k, hk, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [hF, hF]
    exact hmax y hy

omit [Fintype ι] [Fintype ι'] in
/-- A linear bijection preserves the dimension of a set. -/
theorem finrank_vectorSpan_image (F : (ι → ℝ) ≃ₗ[ℝ] (ι' → ℝ)) (S : Set (ι → ℝ)) :
    Module.finrank ℝ (vectorSpan ℝ (F '' S)) = Module.finrank ℝ (vectorSpan ℝ S) := by
  have h := AffineMap.map_vectorSpan (k := ℝ) (F : (ι → ℝ) →ₗ[ℝ] (ι' → ℝ)).toAffineMap (s := S)
  simp only [LinearMap.toAffineMap_linear, LinearMap.coe_toAffineMap, LinearEquiv.coe_coe] at h
  rw [← h, LinearEquiv.finrank_map_eq]

/-- A linear bijection that preserves the dot product preserves strong isomorphism. -/
theorem StronglyIsomorphic.image (F : (ι → ℝ) ≃ₗ[ℝ] (ι' → ℝ))
    (hF : ∀ u g, F u ⬝ᵥ F g = u ⬝ᵥ g) {K L : Set (ι → ℝ)} (h : StronglyIsomorphic K L) :
    StronglyIsomorphic (F '' K) (F '' L) := by
  intro w hw
  obtain ⟨u, rfl⟩ := F.surjective w
  have hu : u ≠ 0 := by
    rintro rfl
    exact hw (map_zero F)
  rw [normalFace_image F hF, normalFace_image F hF, finrank_vectorSpan_image,
    finrank_vectorSpan_image]
  exact h u hu

omit [Fintype ι] [Fintype ι'] in
/-- The linear image of a polytope is a polytope. -/
theorem IsPolytope.image (F : (ι → ℝ) →ₗ[ℝ] (ι' → ℝ)) {K : Set (ι → ℝ)} (hK : IsPolytope K) :
    IsPolytope (F '' K) := by
  obtain ⟨A, hA, hne, rfl⟩ := hK
  exact ⟨F '' A, hA.image F, hne.image F, F.image_convexHull A⟩

omit [Fintype ι'] in
/-- A linear bijection keeps the interior nonempty. -/
theorem interior_image_nonempty (F : (ι → ℝ) ≃ₗ[ℝ] (ι' → ℝ)) {K : Set (ι → ℝ)}
    (hK : (interior K).Nonempty) : (interior (F '' K)).Nonempty := by
  have h := F.toContinuousLinearEquiv.toHomeomorph.image_interior K
  rw [ContinuousLinearEquiv.coe_toHomeomorph, LinearEquiv.coe_toContinuousLinearEquiv'] at h
  rw [← h]
  exact hK.image _

end Relabel

/-- **The Alexandrov–Fenchel inequality for two strongly isomorphic polytopes** ([CP22,
Thm 6.2] for `A = K`, `B = L`, `K₁, …, K_{n−2} ∈ {K, L}`; see the module docstring): for
polytopes `K, L ⊂ ℝⁿ`, `n ≥ 1`, with nonempty interior that are strongly isomorphic, if
`vol(aK + bL) = ∑_{i=0}^{n} C(n, i) a^{n-i} b^i V_i` for all `a, b > 0`, then
`V_{i-1} V_{i+1} ≤ V_i²` for `1 ≤ i ≤ n - 1`. Not in Mathlib; a hypothesis here. The cases
`i = 1` and `i = n - 1` are proved (`mul_le_sq_of_first_or_last`, `MinkowskiQuadratic.lean`). -/
def AlexandrovFenchelStronglyIsomorphic : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ K L : Set (Fin n → ℝ),
    IsPolytope K → IsPolytope L → (interior K).Nonempty → (interior L).Nonempty →
    StronglyIsomorphic K L → ∀ V : ℕ → ℝ,
    (∀ a b : ℝ, 0 < a → 0 < b →
      volume (a • K + b • L) =
        ENNReal.ofReal (∑ i ∈ range (n + 1), (n.choose i : ℝ) * a ^ (n - i) * b ^ i * V i)) →
    ∀ i, 1 ≤ i → i + 1 ≤ n → V (i - 1) * V (i + 1) ≤ V i ^ 2

/-- `AlexandrovFenchelStronglyIsomorphic` for polytopes in `ι → ℝ`, `ι` a finite type with
`n ≥ 1` elements: transport along the relabelling `(ι → ℝ) ≃ (Fin n → ℝ)` of coordinates,
which is linear and preserves volume and the dot product. -/
theorem AlexandrovFenchelStronglyIsomorphic.of_fintype (hAF : AlexandrovFenchelStronglyIsomorphic)
    {ι : Type*} [Fintype ι] (hι : 1 ≤ Fintype.card ι) {K L : Set (ι → ℝ)} (hK : IsPolytope K)
    (hL : IsPolytope L) (hKi : (interior K).Nonempty) (hLi : (interior L).Nonempty)
    (hKL : StronglyIsomorphic K L) (V : ℕ → ℝ)
    (hV : ∀ a b : ℝ, 0 < a → 0 < b →
      volume (a • K + b • L) =
        ENNReal.ofReal (∑ i ∈ range (Fintype.card ι + 1),
          ((Fintype.card ι).choose i : ℝ) * a ^ (Fintype.card ι - i) * b ^ i * V i)) :
    ∀ i, 1 ≤ i → i + 1 ≤ Fintype.card ι → V (i - 1) * V (i + 1) ≤ V i ^ 2 := by
  classical
  let F : (ι → ℝ) ≃ₗ[ℝ] (Fin (Fintype.card ι) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin ι).symm
  refine hAF _ hι (F '' K) (F '' L) (hK.image F.toLinearMap) (hL.image F.toLinearMap)
    (interior_image_nonempty F hKi) (interior_image_nonempty F hLi)
    (hKL.image F (dotProduct_funCongrLeft _)) V fun a b ha hb => ?_
  have h : volume (F '' (a • K + b • L)) = volume (a • F '' K + b • F '' L) :=
    congrArg volume (image_smul_add_smul F.toLinearMap a b K L)
  rw [← h, volume_image_funCongrLeft (Fintype.equivFin ι).symm]
  exact hV a b ha hb

/-- A set with nonempty interior keeps positive volume in `aK + bL` for `a > 0` and `L`
nonempty. -/
theorem volume_smul_add_smul_pos {ι : Type*} [Fintype ι] {K L : Set (ι → ℝ)}
    (hK : (interior K).Nonempty) (hL : L.Nonempty) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    0 < volume (a • K + b • L) := by
  obtain ⟨l, hl⟩ := hL
  have hsub : {b • l} + a • K ⊆ a • K + b • L := by
    rw [add_comm (a • K)]
    exact Set.add_subset_add (Set.singleton_subset_iff.mpr (Set.smul_mem_smul_set hl)) subset_rfl
  have htr : volume ({b • l} + a • K) = volume (a • K) := by
    rw [Set.singleton_add]
    exact measure_vadd volume (b • l) (a • K)
  have hpos : 0 < volume (a • K) := by
    rw [Measure.addHaar_smul_of_nonneg volume ha.le]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos ha _)).ne'
      (Measure.measure_pos_of_nonempty_interior volume hK).ne'
  exact (htr ▸ hpos).trans_le (measure_mono hsub)

/-- `AlexandrovFenchelTwoBodies` implies `AlexandrovFenchelStronglyIsomorphic`: polytopes are
convex bodies, and the coefficients of the volume polynomial are unique
(`bernstein_coeff_eq`), so they are the `V_i` that `AlexandrovFenchelTwoBodies` provides. -/
theorem alexandrovFenchelStronglyIsomorphic_of_twoBodies (hAF : AlexandrovFenchelTwoBodies) :
    AlexandrovFenchelStronglyIsomorphic := by
  intro n hn K L hK hL hKi _ _ V hV i hi hin
  obtain ⟨V', hV', hLC⟩ := hAF n hn K L hK.isConvexBody hL.isConvexBody
  have heq : ∀ j ≤ n, V j = V' j := by
    apply bernstein_coeff_eq
    intro c hc
    have hc1 : 0 < 1 - c := by linarith [hc.2]
    have hpos := volume_smul_add_smul_pos hKi hL.isConvexBody.1 hc1 c
    have h1 := hV (1 - c) c hc1 hc.1
    have h2 := hV' (1 - c) c hc1 hc.1
    rw [h1] at hpos
    rw [h1] at h2
    have hs := ENNReal.ofReal_pos.mp hpos
    have hs' := ENNReal.ofReal_pos.mp (h2 ▸ hpos)
    exact (ENNReal.ofReal_eq_ofReal_iff hs.le hs'.le).mp h2
  rw [heq (i - 1) (by omega), heq (i + 1) hin, heq i (by omega)]
  exact hLC i hi hin

end PosetSharedMiddle
