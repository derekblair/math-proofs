import MathProofs.PosetSharedMiddle.ACPP.StronglyIsomorphic
import Mathlib.Analysis.Convex.Join

/-!
# Faces of polytopes

The face of a set `K ⊂ ℝⁿ` with outer normal direction `u` is `F(K, u)`, the set of points of `K`
at which `⟨u, ·⟩` is largest (`normalFace`, `StronglyIsomorphic.lean`). This file proves the
facts about faces that Minkowski's theorem (`MixedVolume.lean`) uses.

* `normalFace_convexHull`: for a finite set `A`, `F(conv A, u) = conv F(A, u)`. So the faces of
  a polytope are polytopes (`isPolytope_normalFace`), and a polytope has finitely many faces
  (`finite_range_normalFace`).
* `isCompact_normalFace`: the faces of a compact set are compact.
* `mem_normalFace_of_smul_add_smul_mem`: for `a, b > 0`, `x ∈ K` and `y ∈ L`, if `ax + by` lies
  in `F(aK + bL, v)`, then `x ∈ F(K, v)` and `y ∈ F(L, v)`.
* `normalFace_eq_of_normalFace_smul_add_smul_eq`: so for nonempty compact `K` and `L`, the face
  `F(aK + bL, u) = aF(K, u) + bF(L, u)` (`normalFace_smul_add_smul`) determines the faces
  `F(K, u)` and `F(L, u)`.
-/

namespace PosetSharedMiddle

open Set
open scoped Pointwise

variable {ι : Type*} [Fintype ι]

/-- The half-space `{x | ⟨u, x⟩ ≤ c}` is convex. -/
theorem convex_dotProduct_le (u : ι → ℝ) (c : ℝ) : Convex ℝ {x : ι → ℝ | u ⬝ᵥ x ≤ c} :=
  convex_halfSpace_le ⟨fun x y => dotProduct_add u x y, fun r x => dotProduct_smul r u x⟩ c

/-- The hyperplane `{x | ⟨u, x⟩ = c}` is convex. -/
theorem convex_dotProduct_eq (u : ι → ℝ) (c : ℝ) : Convex ℝ {x : ι → ℝ | u ⬝ᵥ x = c} :=
  convex_hyperplane ⟨fun x y => dotProduct_add u x y, fun r x => dotProduct_smul r u x⟩ c

/-- A face of `K` is a subset of `K`. -/
theorem normalFace_subset (K : Set (ι → ℝ)) (u : ι → ℝ) : normalFace K u ⊆ K :=
  fun _ hx => hx.1

/-- The faces of a compact set are compact. -/
theorem isCompact_normalFace {K : Set (ι → ℝ)} (hK : IsCompact K) (u : ι → ℝ) :
    IsCompact (normalFace K u) := by
  have hc : Continuous fun y : ι → ℝ => u ⬝ᵥ y := by
    simp only [dotProduct]
    fun_prop
  have hcl : IsClosed {x : ι → ℝ | ∀ y ∈ K, u ⬝ᵥ y ≤ u ⬝ᵥ x} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_le continuous_const hc
  exact hK.inter_right hcl

/-- **The faces of a polytope.** For a finite set `A` and a direction `u`, the face of `conv A`
with normal `u` is the convex hull of the face `F(A, u)` of `A`: the points of `A` at which
`⟨u, ·⟩` is largest. -/
theorem normalFace_convexHull {A : Set (ι → ℝ)} (hA : A.Finite) (u : ι → ℝ) :
    normalFace (convexHull ℝ A) u = convexHull ℝ (normalFace A u) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [normalFace]
  obtain ⟨x₀, hx₀, hmax⟩ := Set.exists_max_image A (fun x => u ⬝ᵥ x) hA hne
  set M := u ⬝ᵥ x₀ with hM
  -- the face of `A` is the set of points of `A` where `⟨u, ·⟩ = M`
  have hface : ∀ x, x ∈ normalFace A u ↔ x ∈ A ∧ u ⬝ᵥ x = M := fun x =>
    ⟨fun h => ⟨h.1, le_antisymm (hmax x h.1) (h.2 x₀ hx₀)⟩,
      fun h => ⟨h.1, fun y hy => h.2 ▸ hmax y hy⟩⟩
  have hle : convexHull ℝ A ⊆ {x | u ⬝ᵥ x ≤ M} :=
    convexHull_min (fun x hx => hmax x hx) (convex_dotProduct_le u M)
  have heq : convexHull ℝ (normalFace A u) ⊆ {x | u ⬝ᵥ x = M} :=
    convexHull_min (fun x hx => ((hface x).mp hx).2) (convex_dotProduct_eq u M)
  apply Subset.antisymm
  · rintro z ⟨hz, hzmax⟩
    have hzM : M ≤ u ⬝ᵥ z := hzmax x₀ (subset_convexHull ℝ A hx₀)
    rcases (A \ normalFace A u).eq_empty_or_nonempty with h2 | h2
    · exact convexHull_mono (sdiff_eq_empty.mp h2) hz
    have h1 : (normalFace A u).Nonempty := ⟨x₀, (hface x₀).mpr ⟨hx₀, rfl⟩⟩
    have hunion : A = normalFace A u ∪ (A \ normalFace A u) :=
      (union_sdiff_cancel (normalFace_subset A u)).symm
    obtain ⟨x₂, hx₂, hmax₂⟩ :=
      Set.exists_max_image _ (fun x => u ⬝ᵥ x) (hA.subset sdiff_subset) h2
    have hlt : u ⬝ᵥ x₂ < M :=
      lt_of_le_of_ne (hmax x₂ hx₂.1) fun h => hx₂.2 ((hface x₂).mpr ⟨hx₂.1, h⟩)
    have hle₂ : convexHull ℝ (A \ normalFace A u) ⊆ {x | u ⬝ᵥ x ≤ u ⬝ᵥ x₂} :=
      convexHull_min (fun x hx => hmax₂ x hx) (convex_dotProduct_le u _)
    rw [hunion, convexHull_union h1 h2] at hz
    obtain ⟨y₁, hy₁, y₂, hy₂, s, t, hs, ht, hst, rfl⟩ := mem_convexJoin.mp hz
    have hy₁M : u ⬝ᵥ y₁ = M := heq hy₁
    have hy₂M : u ⬝ᵥ y₂ ≤ u ⬝ᵥ x₂ := hle₂ hy₂
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hy₁M]
      at hzM
    have ht0 : t = 0 := by
      by_contra hne
      have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
      have h1 := mul_le_mul_of_nonneg_left hy₂M ht
      have h2 := mul_lt_mul_of_pos_left hlt htpos
      have hsM : s * M = M - t * M := by rw [show s = 1 - t by linarith]; ring
      linarith
    rw [ht0, zero_smul, add_zero, show s = 1 by linarith, one_smul]
    exact hy₁
  · intro z hz
    refine ⟨convexHull_mono (normalFace_subset A u) hz, fun y hy => ?_⟩
    have h1 : u ⬝ᵥ y ≤ M := hle hy
    have h2 : u ⬝ᵥ z = M := heq hz
    linarith

/-- The faces of a polytope are polytopes. -/
theorem isPolytope_normalFace {K : Set (ι → ℝ)} (hK : IsPolytope K) (u : ι → ℝ) :
    IsPolytope (normalFace K u) := by
  obtain ⟨A, hA, hne, rfl⟩ := hK
  obtain ⟨x₀, hx₀, hmax⟩ := Set.exists_max_image A (fun x => u ⬝ᵥ x) hA hne
  exact ⟨normalFace A u, hA.subset (normalFace_subset A u), ⟨x₀, hx₀, hmax⟩,
    normalFace_convexHull hA u⟩

/-- A polytope has finitely many faces. -/
theorem finite_range_normalFace {K : Set (ι → ℝ)} (hK : IsPolytope K) :
    (range (normalFace K)).Finite := by
  obtain ⟨A, hA, -, rfl⟩ := hK
  refine (hA.finite_subsets.image (convexHull ℝ)).subset ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨normalFace A u, normalFace_subset A u, (normalFace_convexHull hA u).symm⟩

/-- If `ax + by` (`a, b > 0`, `x ∈ K`, `y ∈ L`) lies in the face of `aK + bL` with normal `v`,
then `x` and `y` lie in the faces of `K` and `L` with normal `v`. -/
theorem mem_normalFace_of_smul_add_smul_mem {K L : Set (ι → ℝ)} {v x y : ι → ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ K) (hy : y ∈ L)
    (h : a • x + b • y ∈ normalFace (a • K + b • L) v) :
    x ∈ normalFace K v ∧ y ∈ normalFace L v := by
  refine ⟨⟨hx, fun x' hx' => ?_⟩, ⟨hy, fun y' hy' => ?_⟩⟩
  · have h' := h.2 (a • x' + b • y) (add_mem_add (smul_mem_smul_set hx') (smul_mem_smul_set hy))
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h'
    exact le_of_mul_le_mul_left (by linarith) ha
  · have h' := h.2 (a • x + b • y') (add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy'))
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h'
    exact le_of_mul_le_mul_left (by linarith) hb

/-- One inclusion of `normalFace_eq_of_normalFace_smul_add_smul_eq`. -/
theorem normalFace_subset_of_normalFace_smul_add_smul_eq {K L : Set (ι → ℝ)} (hK : IsCompact K)
    (hKne : K.Nonempty) (hL : IsCompact L) (hLne : L.Nonempty) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {u v : ι → ℝ}
    (h : normalFace (a • K + b • L) u = normalFace (a • K + b • L) v) :
    normalFace K u ⊆ normalFace K v ∧ normalFace L u ⊆ normalFace L v := by
  obtain ⟨x₀, hx₀⟩ := normalFace_nonempty hK hKne u
  obtain ⟨y₀, hy₀⟩ := normalFace_nonempty hL hLne u
  have hmem : ∀ x ∈ normalFace K u, ∀ y ∈ normalFace L u,
      a • x + b • y ∈ normalFace (a • K + b • L) v := fun x hx y hy => by
    rw [← h, normalFace_smul_add_smul K L u ha hb]
    exact add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy)
  exact ⟨fun x hx => (mem_normalFace_of_smul_add_smul_mem ha hb hx.1 hy₀.1
      (hmem x hx y₀ hy₀)).1,
    fun y hy => (mem_normalFace_of_smul_add_smul_mem ha hb hx₀.1 hy.1 (hmem x₀ hx₀ y hy)).2⟩

/-- For nonempty compact `K`, `L` and `a, b > 0`, the face `F(aK + bL, u)` determines `F(K, u)`
and `F(L, u)`: if `F(aK + bL, u) = F(aK + bL, v)`, then `F(K, u) = F(K, v)` and
`F(L, u) = F(L, v)`. -/
theorem normalFace_eq_of_normalFace_smul_add_smul_eq {K L : Set (ι → ℝ)} (hK : IsCompact K)
    (hKne : K.Nonempty) (hL : IsCompact L) (hLne : L.Nonempty) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {u v : ι → ℝ}
    (h : normalFace (a • K + b • L) u = normalFace (a • K + b • L) v) :
    normalFace K u = normalFace K v ∧ normalFace L u = normalFace L v := by
  obtain ⟨h1, h2⟩ := normalFace_subset_of_normalFace_smul_add_smul_eq hK hKne hL hLne ha hb h
  obtain ⟨h1', h2'⟩ :=
    normalFace_subset_of_normalFace_smul_add_smul_eq hK hKne hL hLne ha hb h.symm
  exact ⟨h1.antisymm h1', h2.antisymm h2'⟩

end PosetSharedMiddle
