import MathProofs.PosetSharedMiddle.ACPP.FacetRecursion
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Simple polytopes, facet simplicity (CP22 Lemma 6.5), and support perturbations (CP22 Lemma 6.4)

This file develops the theory of simple polytopes in an `m`-dimensional subspace `W ≤ ℝⁿ`:

* `activeFacets W m P x`: the finite set of unit facet normals `u ∈ facetNormals W m P` such that
  `x ∈ normalFace P u`.
* `IsSimpleIn W m P`: every extreme point (vertex) `x ∈ P.extremePoints ℝ` lies in exactly `m`
  facets (`(activeFacets W m P x).card = m`).
* `span_activeFacets_eq` and `le_card_activeFacets_of_mem_extremePoints`: for any full
  `m`-dimensional polytope `P` in `W` (`m ≥ 1`), the active facet normals at every vertex span `W`
  (hence every vertex lies in at least `m` facets).
* `isSimpleIn_two`: every `2`-dimensional polytope is simple.
* `IsSimpleIn.facet` ([CP22, Lemma 6.5]): every facet of a simple `m`-dimensional polytope
  (`m ≥ 2`) is a simple `(m − 1)`-dimensional polytope in `facetSubspace W u`.
* `exists_stronglyIsomorphicIn_support_add` ([CP22, Lemma 6.4]): for any simple full
  `m`-dimensional polytope `P` in `W` (`m ≥ 1`), there exists `ε > 0` such that every perturbation
  `v` with `|v u| < ε` on `facetNormals W m P` is realized as `h_Q = h_P + v` by a simple full
  polytope `Q` strongly isomorphic to `P` in `W`.

## Sources

[CP22] S. H. Chan, I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1, §6.2
(Lemmas 6.4 and 6.5).
-/

namespace PosetSharedMiddle

open MeasureTheory Set
open scoped Pointwise Classical

section ExtremePoints

/-- Every polytope has finitely many extreme points. -/
theorem finite_extremePoints_of_isPolytope {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsPolytope P) :
    (P.extremePoints ℝ).Finite := by
  obtain ⟨A, hA, _, rfl⟩ := hP
  exact hA.subset extremePoints_convexHull_subset

/-- Every polytope is the convex hull of its extreme points (Krein–Milman). -/
theorem convexHull_extremePoints_of_isPolytope {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsPolytope P) :
    convexHull ℝ (P.extremePoints ℝ) = P := by
  have hfin : (P.extremePoints ℝ).Finite := finite_extremePoints_of_isPolytope hP
  have hcpt : IsCompact (convexHull ℝ (P.extremePoints ℝ)) := hfin.isCompact_convexHull (𝕜 := ℝ)
  have hcl : closure (convexHull ℝ (P.extremePoints ℝ)) = P :=
    closure_convexHull_extremePoints hP.isConvexBody.2.1 hP.isConvexBody.2.2
  rw [hcpt.isClosed.closure_eq] at hcl
  exact hcl

/-- Every extreme point of an exposed face `normalFace P u` is an extreme point of `P`. -/
theorem extremePoints_normalFace_subset {n : ℕ} {P : Set (Fin n → ℝ)} (u : Fin n → ℝ) :
    (normalFace P u).extremePoints ℝ ⊆ P.extremePoints ℝ := by
  intro x hx
  refine ⟨(normalFace_subset P u) hx.1, fun y hy z hz hmem => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hmem
  have hle_y : u ⬝ᵥ y ≤ u ⬝ᵥ x := hx.1.2 y hy
  have hle_z : u ⬝ᵥ z ≤ u ⬝ᵥ x := hx.1.2 z hz
  have hdot : u ⬝ᵥ x = a * (u ⬝ᵥ y) + b * (u ⬝ᵥ z) := by
    rw [← hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hy_eq : u ⬝ᵥ y = u ⬝ᵥ x := by
    by_contra hne
    have h1 : a * (u ⬝ᵥ y) < a * (u ⬝ᵥ x) := mul_lt_mul_of_pos_left (lt_of_le_of_ne hle_y hne) ha
    have h2 : b * (u ⬝ᵥ z) ≤ b * (u ⬝ᵥ x) := mul_le_mul_of_nonneg_left hle_z hb.le
    have h3 : a * (u ⬝ᵥ x) + b * (u ⬝ᵥ x) = u ⬝ᵥ x := by linear_combination (u ⬝ᵥ x) * hab
    linarith
  have hz_eq : u ⬝ᵥ z = u ⬝ᵥ x := by
    by_contra hne
    have h1 : a * (u ⬝ᵥ y) ≤ a * (u ⬝ᵥ x) := mul_le_mul_of_nonneg_left hle_y ha.le
    have h2 : b * (u ⬝ᵥ z) < b * (u ⬝ᵥ x) := mul_lt_mul_of_pos_left (lt_of_le_of_ne hle_z hne) hb
    have h3 : a * (u ⬝ᵥ x) + b * (u ⬝ᵥ x) = u ⬝ᵥ x := by linear_combination (u ⬝ᵥ x) * hab
    linarith
  have hyF : y ∈ normalFace P u := ⟨hy, fun w hw => (hx.1.2 w hw).trans_eq hy_eq.symm⟩
  have hzF : z ∈ normalFace P u := ⟨hz, fun w hw => (hx.1.2 w hw).trans_eq hz_eq.symm⟩
  exact hx.2 hyF hzF ⟨a, b, ha, hb, hab, hcomb⟩

/-- Translation preserves extreme points. -/
theorem extremePoints_add_singleton {n : ℕ} (P : Set (Fin n → ℝ)) (p : Fin n → ℝ) :
    (P + {p}).extremePoints ℝ = P.extremePoints ℝ + {p} := by
  ext y
  simp only [Set.mem_add, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨x, hxP, p', rfl, rfl⟩, hex⟩
    refine ⟨x, ⟨hxP, fun a ha b hb hmem => ?_⟩, p', rfl, rfl⟩
    obtain ⟨t₁, t₂, ht₁, ht₂, ht12, hcomb⟩ := hmem
    have ha' : a + p' ∈ P + {p'} := ⟨a, ha, p', rfl, rfl⟩
    have hb' : b + p' ∈ P + {p'} := ⟨b, hb, p', rfl, rfl⟩
    have hmem' : x + p' ∈ openSegment ℝ (a + p') (b + p') := by
      refine ⟨t₁, t₂, ht₁, ht₂, ht12, ?_⟩
      calc t₁ • (a + p') + t₂ • (b + p')
          = (t₁ • a + t₂ • b) + (t₁ + t₂) • p' := by rw [smul_add, smul_add, add_smul]; abel
        _ = x + p' := by rw [hcomb, ht12, one_smul]
    exact add_right_cancel (hex ha' hb' hmem')
  · rintro ⟨x, ⟨hxP, hex⟩, p', hp', rfl⟩
    subst hp'
    refine ⟨⟨x, hxP, p', rfl, rfl⟩, fun a ha b hb hmem => ?_⟩
    obtain ⟨a', ha'P, p₁, hp₁, rfl⟩ := ha
    obtain ⟨b', hb'P, p₂, hp₂, rfl⟩ := hb
    rw [Set.mem_singleton_iff] at hp₁ hp₂
    rw [hp₁] at hmem ⊢
    rw [hp₂] at hmem
    obtain ⟨t₁, t₂, ht₁, ht₂, ht12, hcomb⟩ := hmem
    have hcomb' : t₁ • a' + t₂ • b' = x := by
      have h1 : (t₁ • a' + t₂ • b') + p' = x + p' := by
        calc (t₁ • a' + t₂ • b') + p'
            = (t₁ • a' + t₂ • b') + (t₁ + t₂) • p' := by rw [ht12, one_smul]
          _ = t₁ • (a' + p') + t₂ • (b' + p') := by rw [smul_add, smul_add, add_smul]; abel
          _ = x + p' := hcomb
      exact add_right_cancel h1
    have ha'x : a' = x := hex ha'P hb'P ⟨t₁, t₂, ht₁, ht₂, ht12, hcomb'⟩
    rw [ha'x]

/-- Linear maps injective on a convex set `P` commute with `extremePoints`. -/
theorem extremePoints_image_of_injOn {n m : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    {P : Set (Fin n → ℝ)} (hP : Convex ℝ P) (hinj : Set.InjOn L P) :
    (L '' P).extremePoints ℝ = L '' (P.extremePoints ℝ) := by
  ext y
  constructor
  · rintro ⟨⟨x, hxP, rfl⟩, hex⟩
    refine ⟨x, ⟨hxP, fun a ha b hb hmem => ?_⟩, rfl⟩
    obtain ⟨t₁, t₂, ht₁, ht₂, ht12, hcomb⟩ := hmem
    have hmem' : L x ∈ openSegment ℝ (L a) (L b) :=
      ⟨t₁, t₂, ht₁, ht₂, ht12, by rw [← map_smul, ← map_smul, ← map_add, hcomb]⟩
    exact hinj ha hxP (hex ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hmem')
  · rintro ⟨x, ⟨hxP, hex⟩, rfl⟩
    refine ⟨⟨x, hxP, rfl⟩, fun y₁ hy₁ y₂ hy₂ hmem => ?_⟩
    obtain ⟨a, haP, rfl⟩ := hy₁
    obtain ⟨b, hbP, rfl⟩ := hy₂
    obtain ⟨t₁, t₂, ht₁, ht₂, ht12, hcomb⟩ := hmem
    have hmemP : t₁ • a + t₂ • b ∈ P := hP haP hbP ht₁.le ht₂.le ht12
    have hL : L (t₁ • a + t₂ • b) = L x := by
      rw [map_add, map_smul, map_smul, hcomb]
    have hcomb' : t₁ • a + t₂ • b = x := hinj hmemP hxP hL
    rw [hex haP hbP ⟨t₁, t₂, ht₁, ht₂, ht12, hcomb'⟩]

end ExtremePoints

/-! ### Active facets and simple polytopes -/

section SimpleDefinition

/-- The unit facet normals of `P` (in `W`) whose facets contain `x`. -/
noncomputable def activeFacets {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (m : ℕ)
    (P : Set (Fin n → ℝ)) (x : Fin n → ℝ) : Finset (Fin n → ℝ) :=
  (facetNormals W m P).filter (fun u => x ∈ normalFace P u)

/-- A polytope `P` of dimension `m` in `W` is **simple** if every extreme point (vertex) of `P`
lies in exactly `m` facets of `P`. -/
def IsSimpleIn {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (m : ℕ) (P : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ P.extremePoints ℝ, (activeFacets W m P x).card = m

/-- Helper: every finite family of strictly positive reals has a strictly positive strict lower
bound. -/
private theorem exists_pos_lt_forall {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 < f a) : ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, ε < f a := by
  induction s using Finset.induction with
  | empty => exact ⟨1, zero_lt_one, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | insert a s ha ih =>
      obtain ⟨ε, hε, hle⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
      have hfa := hf a (Finset.mem_insert_self a s)
      refine ⟨min ε (f a / 2), lt_min hε (half_pos hfa), fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hfa)
      · exact lt_of_le_of_lt (min_le_left _ _) (hle b hbs)

/-- At any extreme point `x` of an H-polyhedron `Q = {y | y - p ∈ W ∧ ∀ u ∈ F, u ⬝ᵥ y ≤ b u}`,
the active constraint normals `{u ∈ F | u ⬝ᵥ x = b u}` span `W`. -/
theorem span_active_eq_of_mem_extremePoints {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {F : Finset (Fin n → ℝ)} (hFW : ∀ u ∈ F, u ∈ W) (b : (Fin n → ℝ) → ℝ)
    (p : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ ({y : Fin n → ℝ | y - p ∈ W ∧ ∀ u ∈ F, u ⬝ᵥ y ≤ b u}).extremePoints ℝ) :
    Submodule.span ℝ ((F.filter (fun u => u ⬝ᵥ x = b u) : Finset (Fin n → ℝ)) :
      Set (Fin n → ℝ)) = W := by
  set Q : Set (Fin n → ℝ) := {y : Fin n → ℝ | y - p ∈ W ∧ ∀ u ∈ F, u ⬝ᵥ y ≤ b u}
  set A : Finset (Fin n → ℝ) := F.filter (fun u => u ⬝ᵥ x = b u)
  set S : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (A : Set (Fin n → ℝ))
  have hSW : S ≤ W := by
    rw [Submodule.span_le]
    intro u hu
    exact hFW u (Finset.mem_filter.mp hu).1
  refine le_antisymm hSW ?_
  by_contra hnot
  obtain ⟨w, hwW, hwS⟩ : ∃ w ∈ W, w ∉ S := by
    by_contra hall
    push Not at hall
    exact hnot hall
  -- Project `w` orthogonally off `S` inside `W` using an orthonormal frame of `S`.
  obtain ⟨fS⟩ := exists_orthonormalFrame S rfl
  set v : Fin n → ℝ := w - fS.embed (fS.coord w) with hv_def
  have hvW : v ∈ W := W.sub_mem hwW (hSW (fS.embed_mem _))
  have hvne : v ≠ 0 := fun h0 => hwS (sub_eq_zero.mp h0 ▸ fS.embed_mem _)
  have hvorth : ∀ u ∈ A, u ⬝ᵥ v = 0 := fun u hu => by
    have huS : u ∈ S := Submodule.subset_span hu
    exact fS.sub_embed_coord_orth w huS
  -- Inactive constraints have strict slack at `x`, so `x ± ε • v ∈ Q` for tiny `ε > 0`.
  have hslack : ∀ u ∈ F \ A, 0 < (b u - u ⬝ᵥ x) / (|u ⬝ᵥ v| + 1) := by
    intro u hu
    have huF : u ∈ F := (Finset.mem_sdiff.mp hu).1
    have huNotA : u ∉ A := (Finset.mem_sdiff.mp hu).2
    have hle : u ⬝ᵥ x ≤ b u := hx.1.2 u huF
    have hne : u ⬝ᵥ x ≠ b u := fun heq => huNotA (Finset.mem_filter.mpr ⟨huF, heq⟩)
    exact div_pos (sub_pos.mpr (lt_of_le_of_ne hle hne)) (by positivity)
  obtain ⟨ε, hεpos, hεlt⟩ := exists_pos_lt_forall (F \ A) _ hslack
  have hmemQ : ∀ s : ℝ, |s| ≤ ε → x + s • v ∈ Q := by
    intro s hs
    refine ⟨?_, fun u huF => ?_⟩
    · have hdiff : (x + s • v) - p = (x - p) + s • v := by abel
      rw [hdiff]
      exact W.add_mem hx.1.1 (W.smul_mem s hvW)
    · by_cases huA : u ∈ A
      · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hvorth u huA, mul_zero, add_zero]
        exact hx.1.2 u huF
      · have huFA : u ∈ F \ A := Finset.mem_sdiff.mpr ⟨huF, huA⟩
        have hlt := hεlt u huFA
        rw [lt_div_iff₀ (by positivity)] at hlt
        have h1 : u ⬝ᵥ (x + s • v) = u ⬝ᵥ x + s * (u ⬝ᵥ v) := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have h2 : s * (u ⬝ᵥ v) ≤ |s| * |u ⬝ᵥ v| := by
          rw [← abs_mul]; exact le_abs_self _
        have h3 : |s| * |u ⬝ᵥ v| ≤ ε * (|u ⬝ᵥ v| + 1) := by nlinarith [abs_nonneg (u ⬝ᵥ v)]
        linarith
  have hplus : x + ε • v ∈ Q := hmemQ ε (by rw [abs_of_pos hεpos])
  have hminus : x + (-ε) • v ∈ Q := hmemQ (-ε) (by rw [abs_neg, abs_of_pos hεpos])
  have hmid : x ∈ openSegment ℝ (x + ε • v) (x + (-ε) • v) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by positivity, by positivity, by norm_num, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have heq : x + ε • v = x := hx.2 hplus hminus hmid
  have h0 : ε • v = 0 := by
    have := congrArg (fun z => z - x) heq
    simpa using this
  exact hvne ((smul_eq_zero.mp h0).resolve_left hεpos.ne')

/-- For any full `m`-dimensional polytope `P` in `W` (`m ≥ 1`), the active facet normals at every
extreme point span `W`, so every extreme point lies in at least `m` facets. -/
theorem span_activeFacets_eq {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsFullPolytopeIn W m P) (hm : 1 ≤ m) {x : Fin n → ℝ} (hx : x ∈ P.extremePoints ℝ) :
    Submodule.span ℝ (activeFacets W m P x : Set (Fin n → ℝ)) = W := by
  have hPeq : P = {y : Fin n → ℝ | y - x ∈ W ∧
      ∀ u ∈ facetNormals W m P, u ⬝ᵥ y ≤ support P u} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hyP
      have hyW : y - x ∈ W := by
        rw [← hP.2.1]; exact vsub_mem_vectorSpan ℝ hyP hx.1
      exact ⟨hyW, (mem_iff_forall_facetNormals hP hm hx.1 hyW).mp hyP⟩
    · rintro ⟨hyW, hall⟩
      exact (mem_iff_forall_facetNormals hP hm hx.1 hyW).mpr hall
  have hFW : ∀ u ∈ facetNormals W m P, u ∈ W := fun u hu => ((mem_facetNormals hP hm).mp hu).1
  have hAeq : activeFacets W m P x =
      (facetNormals W m P).filter (fun u => u ⬝ᵥ x = support P u) := by
    ext u
    simp only [activeFacets, Finset.mem_filter]
    constructor
    · rintro ⟨hu, hxF⟩
      exact ⟨hu, support_eq_of_mem_normalFace hxF⟩
    · rintro ⟨hu, hux⟩
      refine ⟨hu, hx.1, fun y hy => ?_⟩
      rw [hux]
      exact le_support hP.1.isConvexBody.2.1 hy
  rw [hAeq]
  exact span_active_eq_of_mem_extremePoints hFW (support P) x (hPeq ▸ hx)

theorem le_card_activeFacets_of_mem_extremePoints {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 1 ≤ m) {x : Fin n → ℝ}
    (hx : x ∈ P.extremePoints ℝ) : m ≤ (activeFacets W m P x).card := by
  have hspan := span_activeFacets_eq hP hm hx
  have hle : Module.finrank ℝ (Submodule.span ℝ (activeFacets W m P x : Set (Fin n → ℝ))) ≤
      (activeFacets W m P x).card := by
    simpa [Finset.coe_sort_coe] using
      finrank_span_le_card (R := ℝ) (activeFacets W m P x : Set (Fin n → ℝ))
  rw [hspan, hP.2.2] at hle
  exact hle

/-- Translation preserves `IsSimpleIn`. -/
theorem isSimpleIn_add_singleton {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsFullPolytopeIn W m P) (hm : 1 ≤ m) (p : Fin n → ℝ) :
    IsSimpleIn W m (P + {p}) ↔ IsSimpleIn W m P := by
  have hact : ∀ x : Fin n → ℝ, activeFacets W m (P + {p}) (x + p) = activeFacets W m P x := by
    intro x
    ext u
    simp only [activeFacets, Finset.mem_filter, facetNormals_add_singleton hP hm p,
      normalFace_add_singleton, Set.mem_add, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, x', hx'F, _, rfl, heq⟩
      exact ⟨hu, add_right_cancel heq ▸ hx'F⟩
    · rintro ⟨hu, hxF⟩
      exact ⟨hu, x, hxF, p, rfl, rfl⟩
  constructor
  · intro hS x hx
    have hx' : x + p ∈ (P + {p}).extremePoints ℝ := by
      rw [extremePoints_add_singleton]
      exact ⟨x, hx, p, rfl, rfl⟩
    have := hS (x + p) hx'
    rwa [hact x] at this
  · intro hS y hy
    rw [extremePoints_add_singleton] at hy
    obtain ⟨x, hx, _, rfl, rfl⟩ := hy
    rw [hact x]
    exact hS x hx

/-- Every `2`-dimensional polytope is simple. -/
theorem isSimpleIn_two {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsFullPolytopeIn W 2 P) : IsSimpleIn W 2 P := by
  intro x hx
  have hge : 2 ≤ (activeFacets W 2 P x).card :=
    le_card_activeFacets_of_mem_extremePoints hP (by omega) hx
  by_contra hne
  have hgt : 2 < (activeFacets W 2 P x).card := lt_of_le_of_ne hge (Ne.symm hne)
  -- Pick three distinct active facet normals `u₁, u₂, u₃`.
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < (activeFacets W 2 P x).card)
  have hcard1 : 1 < ((activeFacets W 2 P x).erase u₁).card := by
    rw [Finset.card_erase_of_mem hu₁]; omega
  obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by omega : 0 < ((activeFacets W 2 P x).erase u₁).card)
  have hcard2 : 0 < (((activeFacets W 2 P x).erase u₁).erase u₂).card := by
    rw [Finset.card_erase_of_mem hu₂]; omega
  obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp hcard2
  have hu₂ne₁ : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂).1
  have hu₂A : u₂ ∈ activeFacets W 2 P x := (Finset.mem_erase.mp hu₂).2
  have hu₃ne₂ : u₃ ≠ u₂ := (Finset.mem_erase.mp hu₃).1
  have hu₃ne₁ : u₃ ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃).2).1
  have hu₃A : u₃ ∈ activeFacets W 2 P x := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃).2).2
  -- Transport via an orthonormal frame of `W` to `Fin 2 → ℝ` and apply
  -- `normalFace_eq_or_eq_of_subset_ridge`.
  obtain ⟨f⟩ := exists_orthonormalFrame W hP.2.2
  set K : Set (Fin 2 → ℝ) := f.coord '' P with hK_def
  have hKpoly : IsPolytope K := hP.1.image f.coord
  have hKint : (interior K).Nonempty :=
    (f.interior_coord_nonempty_iff hP.1.isConvexBody.2.2 hP.1.isConvexBody.1 hP.2.1.le).mpr
      (by rw [hP.2.1, hP.2.2])
  have hfacK : ∀ u ∈ activeFacets W 2 P x,
      Module.finrank ℝ (vectorSpan ℝ (normalFace K (f.coord u))) = Fintype.card (Fin 2) - 1 ∧
        f.coord x ∈ normalFace K (f.coord u) := by
    intro u hu
    have huF : u ∈ facetNormals W 2 P := (Finset.mem_filter.mp hu).1
    have hxu : x ∈ normalFace P u := (Finset.mem_filter.mp hu).2
    have huinfo := (mem_facetNormals hP (by omega)).mp huF
    refine ⟨?_, ?_⟩
    · rw [hK_def, f.normalFace_coord huinfo.1 P,
        f.finrank_vectorSpan_coord ((vectorSpan_subset (normalFace_subset P u)).trans hP.2.1.le),
        huinfo.2.2, Fintype.card_fin]
    · rw [hK_def, f.normalFace_coord huinfo.1 P]
      exact ⟨x, hxu, rfl⟩
  have h1 := hfacK u₁ hu₁
  have h2 := hfacK u₂ hu₂A
  have h3 := hfacK u₃ hu₃A
  have hu₁info := (mem_facetNormals hP (by omega)).mp (Finset.mem_filter.mp hu₁).1
  have hu₂info := (mem_facetNormals hP (by omega)).mp (Finset.mem_filter.mp hu₂A).1
  have hu₃info := (mem_facetNormals hP (by omega)).mp (Finset.mem_filter.mp hu₃A).1
  have hne_neg : u₂ ≠ -u₁ := by
    intro hneg
    subst hneg
    have hxu₁ : x ∈ normalFace P u₁ := (Finset.mem_filter.mp hu₁).2
    have hxu₂ : x ∈ normalFace P (-u₁) := (Finset.mem_filter.mp hu₂A).2
    have hconst : ∀ y ∈ P, u₁ ⬝ᵥ y = u₁ ⬝ᵥ x := fun y hy => by
      have ha := hxu₁.2 y hy
      have hb := hxu₂.2 y hy
      rw [neg_dotProduct, neg_dotProduct] at hb
      linarith
    have h0 : u₁ ⬝ᵥ u₁ = 0 :=
      dotProduct_eq_zero_of_mem_vectorSpan hconst u₁ (hP.2.1.symm ▸ hu₁info.1)
    linarith [hu₁info.2.1]
  -- `normalFace K (f.coord u₁) ∩ normalFace K (f.coord u₂) = {f.coord x}` has dimension 0.
  have hinter_sub : normalFace K (f.coord u₁) ∩ normalFace K (f.coord u₂) ⊆ {f.coord x} := by
    intro y hy
    rw [Set.mem_singleton_iff]
    have hdiff : y - f.coord x ∈
        ridgeSubspace (⊤ : Submodule ℝ (Fin 2 → ℝ)) (f.coord u₁) (f.coord u₂) := by
      refine ⟨⟨Submodule.mem_top, ?_⟩, ?_⟩
      · show f.coord u₁ ⬝ᵥ (y - f.coord x) = 0
        rw [dotProduct_sub, dotProduct_eq_of_mem_normalFace hy.1 h1.2, sub_self]
      · show f.coord u₂ ⬝ᵥ (y - f.coord x) = 0
        rw [dotProduct_sub, dotProduct_eq_of_mem_normalFace hy.2 h2.2, sub_self]
    have hdim0 : Module.finrank ℝ
        (ridgeSubspace (⊤ : Submodule ℝ (Fin 2 → ℝ)) (f.coord u₁) (f.coord u₂)) = 0 := by
      have hf1 : f.coord u₁ ⬝ᵥ f.coord u₁ = 1 := by
        rw [f.dot_coord hu₁info.1 u₁]; exact hu₁info.2.1
      have hf2 : f.coord u₂ ⬝ᵥ f.coord u₂ = 1 := by
        rw [f.dot_coord hu₂info.1 u₂]; exact hu₂info.2.1
      have hfne : f.coord u₂ ≠ f.coord u₁ := fun heq =>
        hu₂ne₁ (f.coord_injOn hu₂info.1 hu₁info.1 heq)
      have hfneneg : f.coord u₂ ≠ -f.coord u₁ := fun heq => by
        rw [← map_neg] at heq
        exact hne_neg (f.coord_injOn hu₂info.1 (W.neg_mem hu₁info.1) heq)
      rw [← facetSubspace_ridgeNormal hf1 hf2 hfne hfneneg]
      have hfu1ne : f.coord u₁ ≠ 0 := fun h0 => by rw [h0, dotProduct_zero] at hf1; norm_num at hf1
      have hsub1 : Module.finrank ℝ
          (facetSubspace (⊤ : Submodule ℝ (Fin 2 → ℝ)) (f.coord u₁)) = 1 := by
        have htop : Module.finrank ℝ (⊤ : Submodule ℝ (Fin 2 → ℝ)) = 2 := by
          rw [finrank_top, finrank_fin_fun]
        have := facetSubspace_finrank htop (Submodule.mem_top : f.coord u₁ ∈ ⊤) hfu1ne
        omega
      have hrne : ridgeNormal (f.coord u₁) (f.coord u₂) ≠ 0 := fun h0 => by
        have hd := ridgeNormal_dot_self hf1 hf2 hfne hfneneg
        rw [h0, dotProduct_zero] at hd; norm_num at hd
      have := facetSubspace_finrank hsub1
        (ridgeNormal_mem_facetSubspace Submodule.mem_top Submodule.mem_top hf1) hrne
      omega
    have hbot : ridgeSubspace (⊤ : Submodule ℝ (Fin 2 → ℝ)) (f.coord u₁) (f.coord u₂) = ⊥ :=
      Submodule.finrank_eq_zero.mp hdim0
    rw [hbot, Submodule.mem_bot] at hdiff
    exact sub_eq_zero.mp hdiff
  have hinter_eq : normalFace K (f.coord u₁) ∩ normalFace K (f.coord u₂) = {f.coord x} :=
    Set.Subset.antisymm hinter_sub (Set.singleton_subset_iff.mpr ⟨h1.2, h2.2⟩)
  have hGdim : Module.finrank ℝ
      (vectorSpan ℝ (normalFace K (f.coord u₁) ∩ normalFace K (f.coord u₂))) =
      Fintype.card (Fin 2) - 2 := by
    rw [hinter_eq, vectorSpan_singleton, finrank_bot, Fintype.card_fin]
  have hor := normalFace_eq_or_eq_of_subset_ridge hKpoly hKint (by simp) h1.1 h2.1 h3.1 hGdim
    ⟨f.coord x, h1.2, h2.2⟩ (hinter_eq ▸ Set.singleton_subset_iff.mpr h3.2)
  -- Pull back equality of facets from `K` to `P` and contradict `u₃ ≠ u₁, u₃ ≠ u₂`.
  have hpull : ∀ {a b : Fin n → ℝ}, a ∈ facetNormals W 2 P → b ∈ facetNormals W 2 P →
      normalFace K (f.coord a) = normalFace K (f.coord b) → a = b := by
    intro a b haF hbF heq
    have hainfo := (mem_facetNormals hP (by omega)).mp haF
    have hbinfo := (mem_facetNormals hP (by omega)).mp hbF
    have hFaceEq : normalFace P a = normalFace P b := by
      have hinjP : Set.InjOn f.coord P := fun p₁ hp₁ p₂ hp₂ hp12 => by
        have hdiff : p₁ - p₂ ∈ W := hP.2.1 ▸ vsub_mem_vectorSpan ℝ hp₁ hp₂
        have h0 : f.coord (p₁ - p₂) = 0 := by rw [map_sub, hp12, sub_self]
        exact sub_eq_zero.mp ((f.coord_eq_zero_iff hdiff).mp h0)
      rw [hK_def, f.normalFace_coord hainfo.1 P, f.normalFace_coord hbinfo.1 P] at heq
      ext z
      constructor
      · intro hza
        have hfz : f.coord z ∈ f.coord '' normalFace P b := heq ▸ ⟨z, hza, rfl⟩
        obtain ⟨z', hz'b, hz'eq⟩ := hfz
        exact hinjP ((normalFace_subset P b) hz'b) ((normalFace_subset P a) hza) hz'eq ▸ hz'b
      · intro hzb
        have hfz : f.coord z ∈ f.coord '' normalFace P a := heq.symm ▸ ⟨z, hzb, rfl⟩
        obtain ⟨z', hz'a, hz'eq⟩ := hfz
        exact hinjP ((normalFace_subset P a) hz'a) ((normalFace_subset P b) hzb) hz'eq ▸ hz'a
    exact eq_of_normalFace_eq_facet hP (by omega) hainfo.1 hbinfo.1 hainfo.2.1 hbinfo.2.1
      hainfo.2.2 hFaceEq
  rcases hor with h31 | h32
  · exact hu₃ne₁ (hpull (Finset.mem_filter.mp hu₃A).1 (Finset.mem_filter.mp hu₁).1 h31)
  · exact hu₃ne₂ (hpull (Finset.mem_filter.mp hu₃A).1 (Finset.mem_filter.mp hu₂A).1 h32)

/-- **[CP22, Lemma 6.5]**: every facet of a simple `m`-dimensional polytope (`m ≥ 2`) in `W` is
a simple `(m − 1)`-dimensional polytope in `facetSubspace W u`. -/
theorem IsSimpleIn.facet {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {P : Set (Fin n → ℝ)}
    (hP : IsFullPolytopeIn W m P) (hm : 2 ≤ m) (hS : IsSimpleIn W m P)
    {u : Fin n → ℝ} (hu : u ∈ facetNormals W m P) :
    IsSimpleIn (facetSubspace W u) (m - 1) (normalFace P u) := by
  have hF := isFullPolytopeIn_facet hP (by omega) hu
  intro x hxF
  have hxP : x ∈ P.extremePoints ℝ := extremePoints_normalFace_subset u hxF
  have hge : m - 1 ≤ (activeFacets (facetSubspace W u) (m - 1) (normalFace P u) x).card :=
    le_card_activeFacets_of_mem_extremePoints hF (by omega) hxF
  have hsub : activeFacets (facetSubspace W u) (m - 1) (normalFace P u) x ⊆
      ((activeFacets W m P x).erase u).image (ridgeNormal u) := by
    intro w hw
    have hwFN : w ∈ facetNormals (facetSubspace W u) (m - 1) (normalFace P u) :=
      (Finset.mem_filter.mp hw).1
    have hxw : x ∈ normalFace (normalFace P u) w := (Finset.mem_filter.mp hw).2
    obtain ⟨v, hrv, rfl⟩ := exists_ridge_of_mem_facetNormals_facet hP hm hu hwFN
    rw [normalFace_ridgeNormal_eq_inter hP hm hrv] at hxw
    exact Finset.mem_image.mpr
      ⟨v, Finset.mem_erase.mpr ⟨hrv.ne hP hm, Finset.mem_filter.mpr ⟨hrv.2.1, hxw.2⟩⟩, rfl⟩
  have huAct : u ∈ activeFacets W m P x := Finset.mem_filter.mpr ⟨hu, hxF.1⟩
  have hle : (activeFacets (facetSubspace W u) (m - 1) (normalFace P u) x).card ≤ m - 1 := by
    calc (activeFacets (facetSubspace W u) (m - 1) (normalFace P u) x).card
        ≤ (((activeFacets W m P x).erase u).image (ridgeNormal u)).card :=
          Finset.card_le_card hsub
      _ ≤ ((activeFacets W m P x).erase u).card := Finset.card_image_le
      _ = (activeFacets W m P x).card - 1 := Finset.card_erase_of_mem huAct
      _ = m - 1 := by rw [hS x hxP]
  exact le_antisymm hle hge

end SimpleDefinition

/-! ### CP22 Lemma 6.4 (small support perturbations of simple polytopes) -/

section Perturbation

/-- Linear algebra data attached to an `m`-element linearly independent subset `B` of `ℝᵐ`. -/
private structure BasisData {m : ℕ} (B : Finset (Fin m → ℝ)) where
  equiv : Fin m ≃ B
  li : LinearIndependent ℝ (fun i : Fin m => (equiv i : Fin m → ℝ))
  evalEquiv : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)
  evalEquiv_apply : ∀ x i, evalEquiv x i = (equiv i : Fin m → ℝ) ⬝ᵥ x

private noncomputable def mkBasisData {m : ℕ} (B : Finset (Fin m → ℝ)) (hcard : B.card = m)
    (hli : LinearIndependent ℝ (fun u : B => (u : Fin m → ℝ))) : BasisData B := by
  let e : Fin m ≃ B := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  have hli' : LinearIndependent ℝ (fun i : Fin m => (e i : Fin m → ℝ)) :=
    hli.comp e e.injective
  have hspan : Submodule.span ℝ (Set.range (fun i : Fin m => (e i : Fin m → ℝ))) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hli', finrank_fin_fun, Fintype.card_fin])
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x i => (e i : Fin m → ℝ) ⬝ᵥ x
      map_add' := fun x y => funext fun i => dotProduct_add _ _ _
      map_smul' := fun c x => funext fun i => by
        simp only [dotProduct_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have horth : ∀ w : Fin m → ℝ, w ⬝ᵥ x = 0 := by
      intro w
      have hw : w ∈ Submodule.span ℝ (Set.range (fun i : Fin m => (e i : Fin m → ℝ))) := by
        rw [hspan]; trivial
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
        rw [add_dotProduct, ha, hb, add_zero]) (fun c a _ ha => by
        rw [smul_dotProduct, ha, smul_zero]) hw
      rintro _ ⟨i, rfl⟩
      exact congrFun hx i
    ext i
    have := horth (Pi.single i 1)
    simpa [single_dotProduct] using this
  have hLbij : Function.Bijective L := ⟨hLinj, LinearMap.injective_iff_surjective.mp hLinj⟩
  exact ⟨e, hli', LinearEquiv.ofBijective L hLbij, fun _ _ => rfl⟩

private noncomputable def BasisData.vec {m : ℕ} {B : Finset (Fin m → ℝ)} (d : BasisData B)
    (i : Fin m) : Fin m → ℝ := (d.equiv i : Fin m → ℝ)

private noncomputable def BasisData.sol {m : ℕ} {B : Finset (Fin m → ℝ)} (d : BasisData B)
    (b : (Fin m → ℝ) → ℝ) : Fin m → ℝ :=
  d.evalEquiv.symm (fun i => b (d.vec i))

private theorem BasisData.dot_sol {m : ℕ} {B : Finset (Fin m → ℝ)} (d : BasisData B)
    (b : (Fin m → ℝ) → ℝ) {u : Fin m → ℝ} (hu : u ∈ B) :
    u ⬝ᵥ d.sol b = b u := by
  set i := d.equiv.symm ⟨u, hu⟩
  have hi : d.vec i = u := by
    show (d.equiv (d.equiv.symm ⟨u, hu⟩) : Fin m → ℝ) = u
    simp
  rw [← hi, BasisData.vec, ← d.evalEquiv_apply, BasisData.sol, LinearEquiv.apply_symm_apply]
  rfl

private theorem BasisData.eq_sol_of_forall_dot {m : ℕ} {B : Finset (Fin m → ℝ)} (d : BasisData B)
    (b : (Fin m → ℝ) → ℝ) {x : Fin m → ℝ} (hx : ∀ u ∈ B, u ⬝ᵥ x = b u) :
    x = d.sol b := by
  apply d.evalEquiv.injective
  ext i
  rw [d.evalEquiv_apply, BasisData.sol, LinearEquiv.apply_symm_apply]
  exact hx (d.vec i) (d.equiv i).2

private noncomputable def BasisData.dual {m : ℕ} {B : Finset (Fin m → ℝ)} (d : BasisData B)
    (i : Fin m) : Fin m → ℝ :=
  d.evalEquiv.symm (Pi.single i (-1))

private theorem BasisData.dot_dual {m : ℕ} {B : Finset (Fin m → ℝ)} (d : BasisData B)
    (i j : Fin m) : d.vec j ⬝ᵥ d.dual i = if j = i then -1 else 0 := by
  rw [BasisData.vec, ← d.evalEquiv_apply, BasisData.dual, LinearEquiv.apply_symm_apply]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

private noncomputable def BasisData.basis {m : ℕ} {B : Finset (Fin m → ℝ)} (d : BasisData B) :
    Module.Basis (Fin m) ℝ (Fin m → ℝ) :=
  Module.Basis.mk d.li (le_of_eq (Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card d.li, finrank_fin_fun, Fintype.card_fin])).symm)

private theorem BasisData.sum_repr {m : ℕ} {B : Finset (Fin m → ℝ)} (d : BasisData B)
    (w : Fin m → ℝ) : ∑ i : Fin m, (d.basis.repr w i) • d.vec i = w := by
  have h := d.basis.sum_repr w
  simpa [BasisData.basis, BasisData.vec] using h

private theorem BasisData.decomp_dual {m : ℕ} {B : Finset (Fin m → ℝ)} (d : BasisData B)
    (z : Fin m → ℝ) : z = ∑ i : Fin m, (-(d.vec i ⬝ᵥ z)) • d.dual i := by
  apply d.evalEquiv.injective
  rw [map_sum]
  ext j
  rw [Finset.sum_apply, d.evalEquiv_apply]
  have hterm : ∀ i : Fin m,
      d.evalEquiv ((-(d.vec i ⬝ᵥ z)) • d.dual i) j = if j = i then d.vec i ⬝ᵥ z else 0 := by
    intro i
    rw [map_smul, Pi.smul_apply, smul_eq_mul, d.evalEquiv_apply]
    change -(d.vec i ⬝ᵥ z) * (d.vec j ⬝ᵥ d.dual i) = _
    rw [d.dot_dual]
    split_ifs <;> ring
  simp_rw [hterm]
  simp [BasisData.vec]

private noncomputable def BasisData.lipConst {m : ℕ} {B : Finset (Fin m → ℝ)} (d : BasisData B)
    (u : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, |u ⬝ᵥ d.evalEquiv.symm (Pi.single i 1)|

private theorem BasisData.lipConst_nonneg {m : ℕ} {B : Finset (Fin m → ℝ)} (d : BasisData B)
    (u : Fin m → ℝ) : 0 ≤ d.lipConst u :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem BasisData.abs_dot_sol_sub_le {m : ℕ} {B : Finset (Fin m → ℝ)} (d : BasisData B)
    (b₁ b₂ : (Fin m → ℝ) → ℝ) (u : Fin m → ℝ) {δ : ℝ}
    (hb : ∀ w ∈ B, |b₁ w - b₂ w| ≤ δ) :
    |u ⬝ᵥ (d.sol b₁ - d.sol b₂)| ≤ d.lipConst u * δ := by
  have hdiff : d.sol b₁ - d.sol b₂ =
      ∑ i : Fin m, (b₁ (d.vec i) - b₂ (d.vec i)) • d.evalEquiv.symm (Pi.single i 1) := by
    rw [BasisData.sol, BasisData.sol, ← map_sub]
    have hvec : (fun i => b₁ (d.vec i)) - (fun i => b₂ (d.vec i)) =
        ∑ i : Fin m, (b₁ (d.vec i) - b₂ (d.vec i)) • Pi.single i (1 : ℝ) := by
      ext j
      rw [Pi.sub_apply, Finset.sum_apply]
      simp [Pi.single_apply]
    rw [hvec, map_sum]
    refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [hdiff, dotProduct_sum]
  calc |∑ i : Fin m, u ⬝ᵥ ((b₁ (d.vec i) - b₂ (d.vec i)) • d.evalEquiv.symm (Pi.single i 1))|
      ≤ ∑ i : Fin m, |u ⬝ᵥ ((b₁ (d.vec i) - b₂ (d.vec i)) • d.evalEquiv.symm (Pi.single i 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |b₁ (d.vec i) - b₂ (d.vec i)| * |u ⬝ᵥ d.evalEquiv.symm (Pi.single i 1)| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dotProduct_smul, smul_eq_mul, abs_mul]
    _ ≤ ∑ i : Fin m, δ * |u ⬝ᵥ d.evalEquiv.symm (Pi.single i 1)| := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hb (d.vec i) (d.equiv i).2) (abs_nonneg _)
    _ = d.lipConst u * δ := by
        rw [← Finset.mul_sum, mul_comm]; rfl

/-- Helper: any spanning finite set `A ⊆ ℝᵐ` contains a linearly independent subset of size `m`. -/
private theorem exists_subset_basis_of_span_top {m : ℕ} {A : Finset (Fin m → ℝ)}
    (hspan : Submodule.span ℝ (A : Set (Fin m → ℝ)) = ⊤) :
    ∃ B : Finset (Fin m → ℝ), B ⊆ A ∧ B.card = m ∧
      LinearIndependent ℝ (fun u : B => (u : Fin m → ℝ)) := by
  obtain ⟨s, hsA, hspan_s, hli_s⟩ := exists_linearIndependent ℝ (A : Set (Fin m → ℝ))
  have hsfin : s.Finite := A.finite_toSet.subset hsA
  set B : Finset (Fin m → ℝ) := hsfin.toFinset
  have hBcoe : (B : Set (Fin m → ℝ)) = s := hsfin.coe_toFinset
  have hBA : B ⊆ A := fun x hx => hsA (hBcoe ▸ hx)
  have hliB : LinearIndependent ℝ (fun u : B => (u : Fin m → ℝ)) := by
    have h1 : LinearIndependent ℝ (fun x : s => (x : Fin m → ℝ)) := hli_s
    let e : B ≃ s := Equiv.subtypeEquivRight fun x => by
      rw [← hBcoe, Finset.mem_coe]
    exact h1.comp e e.injective
  have hBspan : Submodule.span ℝ (B : Set (Fin m → ℝ)) = ⊤ := by
    rw [hBcoe, hspan_s, hspan]
  have hBcard : B.card = m := by
    have h1 := finrank_span_eq_card hliB
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, hBspan, finrank_top, finrank_fin_fun] at h1
    simpa [Fintype.card_coe] using h1.symm
  exact ⟨B, hBA, hBcard, hliB⟩

/-- Helper: given a set `Q = {x : Fin m → ℝ | ∀ u ∈ F, u ⬝ᵥ x ≤ b u}` and a basis `B ⊆ F` whose
solution `x_B = d.sol b` satisfies `∀ u ∈ F \ B, u ⬝ᵥ x_B < b u`, `x_B` is an extreme point of
`Q`, and for any `w : Fin m → ℝ`:
(1) `x_B ∈ normalFace Q w ↔ ∀ i, 0 ≤ d.basis.repr w i`;
(2) if `x_B ∈ normalFace Q w`, then `vectorSpan ℝ (normalFace Q w)` equals the span of
`{d.dual i | d.basis.repr w i = 0}`. -/
private theorem simple_vertex_normalCone_and_vectorSpan {m : ℕ} {F B : Finset (Fin m → ℝ)}
    (hBF : B ⊆ F) (d : BasisData B) (b : (Fin m → ℝ) → ℝ)
    (hslack : ∀ u ∈ F \ B, u ⬝ᵥ d.sol b < b u) :
    let Q : Set (Fin m → ℝ) := {x : Fin m → ℝ | ∀ u ∈ F, u ⬝ᵥ x ≤ b u}
    d.sol b ∈ Q.extremePoints ℝ ∧
    (∀ w : Fin m → ℝ, d.sol b ∈ normalFace Q w ↔ ∀ i : Fin m, 0 ≤ d.basis.repr w i) ∧
    (∀ w : Fin m → ℝ, d.sol b ∈ normalFace Q w →
      vectorSpan ℝ (normalFace Q w) =
        Submodule.span ℝ ((fun i => d.dual i) '' {i : Fin m | d.basis.repr w i = 0})) := by
  intro Q
  set xB := d.sol b with hxB_def
  have hxBQ : xB ∈ Q := fun u huF => by
    by_cases huB : u ∈ B
    · exact le_of_eq (d.dot_sol b huB)
    · exact (hslack u (Finset.mem_sdiff.mpr ⟨huF, huB⟩)).le
  -- Small positive steps along `d.dual i` stay in `Q`.
  have hstep : ∀ i : Fin m, ∃ t : ℝ, 0 < t ∧ xB + t • d.dual i ∈ Q := by
    intro i
    have hpos : ∀ u ∈ F \ B, 0 < (b u - u ⬝ᵥ xB) / (|u ⬝ᵥ d.dual i| + 1) := fun u hu =>
      div_pos (sub_pos.mpr (hslack u hu)) (by positivity)
    obtain ⟨t, htpos, htlt⟩ := exists_pos_lt_forall (F \ B) _ hpos
    refine ⟨t, htpos, fun u huF => ?_⟩
    by_cases huB : u ∈ B
    · set j := d.equiv.symm ⟨u, huB⟩
      have hj : d.vec j = u := by
        show (d.equiv (d.equiv.symm ⟨u, huB⟩) : Fin m → ℝ) = u; simp
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, d.dot_sol b huB, ← hj, d.dot_dual]
      split_ifs <;> linarith
    · have huFB : u ∈ F \ B := Finset.mem_sdiff.mpr ⟨huF, huB⟩
      have hlt := htlt u huFB
      rw [lt_div_iff₀ (by positivity)] at hlt
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hle : t * (u ⬝ᵥ d.dual i) ≤ t * (|u ⬝ᵥ d.dual i| + 1) := by
        nlinarith [le_abs_self (u ⬝ᵥ d.dual i), abs_nonneg (u ⬝ᵥ d.dual i)]
      linarith
  -- (0) `xB` is an extreme point of `Q`.
  have hxBext : xB ∈ Q.extremePoints ℝ := by
    refine ⟨hxBQ, fun y hy z hz hmem => ?_⟩
    obtain ⟨t₁, t₂, ht₁, ht₂, ht12, hcomb⟩ := hmem
    have hyB : ∀ u ∈ B, u ⬝ᵥ y = b u := by
      intro u huB
      have h1 : u ⬝ᵥ y ≤ b u := hy u (hBF huB)
      have h2 : u ⬝ᵥ z ≤ b u := hz u (hBF huB)
      have h3 : u ⬝ᵥ xB = t₁ * (u ⬝ᵥ y) + t₂ * (u ⬝ᵥ z) := by
        rw [← hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      rw [d.dot_sol b huB] at h3
      by_contra hne
      have ha1 : t₁ * (u ⬝ᵥ y) < t₁ * b u := mul_lt_mul_of_pos_left (lt_of_le_of_ne h1 hne) ht₁
      have ha2 : t₂ * (u ⬝ᵥ z) ≤ t₂ * b u := mul_le_mul_of_nonneg_left h2 ht₂.le
      have ha3 : t₁ * b u + t₂ * b u = b u := by linear_combination b u * ht12
      linarith
    exact d.eq_sol_of_forall_dot b hyB
  -- (1) Normal cone characterization.
  have hcone : ∀ w : Fin m → ℝ, xB ∈ normalFace Q w ↔ ∀ i : Fin m, 0 ≤ d.basis.repr w i := by
    intro w
    constructor
    · intro hxF i
      by_contra hlt
      push Not at hlt
      obtain ⟨t, htpos, hxtQ⟩ := hstep i
      have hle := hxF.2 (xB + t • d.dual i) hxtQ
      have hwd : w ⬝ᵥ d.dual i = -(d.basis.repr w i) := by
        conv_lhs => rw [← d.sum_repr w]
        rw [sum_dotProduct]
        have hterm : ∀ j : Fin m,
            ((d.basis.repr w j) • d.vec j) ⬝ᵥ d.dual i =
              if j = i then -(d.basis.repr w i) else 0 := by
          intro j
          rw [smul_dotProduct, smul_eq_mul, d.dot_dual]
          split_ifs with hji
          · subst hji; ring
          · ring
        simp_rw [hterm]
        simp
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hwd] at hle
      nlinarith
    · intro hnn
      refine ⟨hxBQ, fun z hzQ => ?_⟩
      conv_lhs => rw [← d.sum_repr w]
      conv_rhs => rw [← d.sum_repr w]
      rw [sum_dotProduct, sum_dotProduct]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        show d.vec i ⬝ᵥ xB = b (d.vec i) from d.dot_sol b (d.equiv i).2]
      exact mul_le_mul_of_nonneg_left (hzQ (d.vec i) (hBF (d.equiv i).2)) (hnn i)
  -- (2) Exact `vectorSpan` of `normalFace Q w`.
  have hvspan : ∀ w : Fin m → ℝ, xB ∈ normalFace Q w →
      vectorSpan ℝ (normalFace Q w) =
        Submodule.span ℝ ((fun i => d.dual i) '' {i : Fin m | d.basis.repr w i = 0}) := by
    intro w hxF
    have hnn := (hcone w).mp hxF
    apply le_antisymm
    · -- Every `z ∈ vectorSpan ℝ (normalFace Q w)` satisfies `d.vec i ⬝ᵥ z = 0` for `c_i > 0`.
      have htight : ∀ y ∈ normalFace Q w, ∀ i : Fin m, 0 < d.basis.repr w i →
          d.vec i ⬝ᵥ y = b (d.vec i) := by
        intro y hyF i hci
        have hweq : w ⬝ᵥ y = w ⬝ᵥ xB := dotProduct_eq_of_mem_normalFace hyF hxF
        have hsum0 : ∑ j : Fin m, d.basis.repr w j * (b (d.vec j) - d.vec j ⬝ᵥ y) = 0 := by
          have h1 : w ⬝ᵥ xB - w ⬝ᵥ y = 0 := by linarith
          conv_lhs at h1 => rw [← d.sum_repr w]
          rw [sum_dotProduct, sum_dotProduct, ← Finset.sum_sub_distrib] at h1
          refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans h1
          rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
            show d.vec j ⬝ᵥ xB = b (d.vec j) from d.dot_sol b (d.equiv j).2]
          ring
        have hterm_nn : ∀ j ∈ Finset.univ,
            0 ≤ d.basis.repr w j * (b (d.vec j) - d.vec j ⬝ᵥ y) := fun j _ =>
          mul_nonneg (hnn j) (sub_nonneg.mpr (hyF.1 (d.vec j) (hBF (d.equiv j).2)))
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 i (Finset.mem_univ i)
        have hsub0 : b (d.vec i) - d.vec i ⬝ᵥ y = 0 := (mul_eq_zero.mp hi0).resolve_left hci.ne'
        linarith
      intro z hz
      rw [d.decomp_dual z]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hci : d.basis.repr w i = 0
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hci, rfl⟩)
      · have hpos : 0 < d.basis.repr w i := lt_of_le_of_ne (hnn i) (Ne.symm hci)
        have h0 : d.vec i ⬝ᵥ z = 0 :=
          dotProduct_eq_zero_of_mem_vectorSpan (fun y hy => htight y hy i hpos) z hz
        rw [h0, neg_zero, zero_smul]
        exact Submodule.zero_mem _
    · -- Every `d.dual i` with `c_i = 0` gives `xB + t • d.dual i ∈ normalFace Q w`.
      rw [Submodule.span_le]
      rintro _ ⟨i, hci, rfl⟩
      obtain ⟨t, htpos, hxtQ⟩ := hstep i
      have hwd : w ⬝ᵥ d.dual i = 0 := by
        have hci' : d.basis.repr w i = 0 := hci
        conv_lhs => rw [← d.sum_repr w]
        rw [sum_dotProduct]
        have hterm : ∀ j : Fin m,
            ((d.basis.repr w j) • d.vec j) ⬝ᵥ d.dual i =
              if j = i then -(d.basis.repr w i) else 0 := by
          intro j
          rw [smul_dotProduct, smul_eq_mul, d.dot_dual]
          split_ifs with hji
          · subst hji; ring
          · ring
        simp_rw [hterm]
        simp [hci']
      have hxtF : xB + t • d.dual i ∈ normalFace Q w := by
        refine ⟨hxtQ, fun y hyQ => ?_⟩
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hwd, mul_zero, add_zero]
        exact hxF.2 y hyQ
      have hmem : t • d.dual i ∈ vectorSpan ℝ (normalFace Q w) := by
        have h := vsub_mem_vectorSpan ℝ hxtF hxF
        simpa [vsub_eq_sub] using h
      have hmem' := Submodule.smul_mem _ t⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ htpos.ne', one_smul] at hmem'
  exact ⟨hxBext, hcone, hvspan⟩

/-- **[CP22, Lemma 6.4] in `ℝᵐ`**: for a simple polytope `K ⊂ ℝᵐ` (`m ≥ 1`) with `0 ∈ interior K`,
there exists `ε > 0` such that every perturbation `v` with `|v u| < ε` on `facetNormals ⊤ m K` is
realized as `h_Q = h_K + v` by a simple polytope `Q ⊂ ℝᵐ` with `0 ∈ interior Q` and
`StronglyIsomorphic Q K`. -/
theorem exists_stronglyIsomorphic_support_add_top {m : ℕ} {K : Set (Fin m → ℝ)}
    (hK : IsPolytope K) (h0 : (0 : Fin m → ℝ) ∈ interior K) (hm : 1 ≤ m)
    (hS : IsSimpleIn (⊤ : Submodule ℝ (Fin m → ℝ)) m K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : (Fin m → ℝ) → ℝ,
      (∀ u ∈ facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m K, |v u| < ε) →
      ∃ Q : Set (Fin m → ℝ), IsPolytope Q ∧ (0 : Fin m → ℝ) ∈ interior Q ∧
        IsSimpleIn (⊤ : Submodule ℝ (Fin m → ℝ)) m Q ∧ StronglyIsomorphic Q K ∧
        ∀ u ∈ facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m K,
          support Q u = support K u + v u := by
  have hKfull : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin m → ℝ)) m K := by
    refine ⟨hK, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
    exact (interior_nonempty_iff_finrank_vectorSpan hK.isConvexBody.2.2 hK.isConvexBody.1).mp ⟨0, h0⟩
  set F : Finset (Fin m → ℝ) := facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m K with hF_def
  set b₀ : (Fin m → ℝ) → ℝ := support K with hb₀_def
  have hKeq : K = {x : Fin m → ℝ | ∀ u ∈ F, u ⬝ᵥ x ≤ b₀ u} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    exact mem_iff_forall_facetNormals hKfull hm (interior_subset h0) Submodule.mem_top
  have hb₀_pos : ∀ u ∈ F, 0 < b₀ u := fun u hu =>
    support_pos_of_mem_interior hK.isConvexBody.2.1 hK.isConvexBody.1 h0
      (facetNormals_ne_zero hKfull hm hu)
  -- Enumerate all `m`-element linearly independent subsets `B ⊆ F`.
  set ℬ : Finset (Finset (Fin m → ℝ)) :=
    F.powerset.filter (fun B => B.card = m ∧ LinearIndependent ℝ (fun u : B => (u : Fin m → ℝ)))
  -- Attach `BasisData B` to every `B ∈ ℬ`.
  let dOf : (B : ℬ) → BasisData B.1 := fun B =>
    mkBasisData B.1 (Finset.mem_filter.mp B.2).2.1 (Finset.mem_filter.mp B.2).2.2
  -- Classify `B ∈ ℬ` into `sol b₀ ∈ K` (`ℬ_in`) vs `sol b₀ ∉ K` (`ℬ_out`).
  have hIn_slack : ∀ B : ℬ, (dOf B).sol b₀ ∈ K →
      ∀ u ∈ F \ B.1, u ⬝ᵥ (dOf B).sol b₀ < b₀ u := by
    intro B hBin u hu
    have huF : u ∈ F := (Finset.mem_sdiff.mp hu).1
    have huNotB : u ∉ B.1 := (Finset.mem_sdiff.mp hu).2
    have hBF : B.1 ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp B.2).1
    -- `x = (dOf B).sol b₀` is an extreme point of `K` with `B ⊆ activeFacets x`.
    have hxext : (dOf B).sol b₀ ∈ K.extremePoints ℝ := by
      refine ⟨hBin, fun y hy z hz hmem => ?_⟩
      obtain ⟨t₁, t₂, ht₁, ht₂, ht12, hcomb⟩ := hmem
      have hyB : ∀ w ∈ B.1, w ⬝ᵥ y = b₀ w := fun w hw => by
        have h1 : w ⬝ᵥ y ≤ b₀ w := le_support hK.isConvexBody.2.1 hy
        have h2 : w ⬝ᵥ z ≤ b₀ w := le_support hK.isConvexBody.2.1 hz
        have h3 : w ⬝ᵥ (dOf B).sol b₀ = t₁ * (w ⬝ᵥ y) + t₂ * (w ⬝ᵥ z) := by
          rw [← hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        rw [(dOf B).dot_sol b₀ hw] at h3
        by_contra hne
        have ha1 : t₁ * (w ⬝ᵥ y) < t₁ * b₀ w := mul_lt_mul_of_pos_left (lt_of_le_of_ne h1 hne) ht₁
        have ha2 : t₂ * (w ⬝ᵥ z) ≤ t₂ * b₀ w := mul_le_mul_of_nonneg_left h2 ht₂.le
        have ha3 : t₁ * b₀ w + t₂ * b₀ w = b₀ w := by linear_combination b₀ w * ht12
        linarith
      exact (dOf B).eq_sol_of_forall_dot b₀ hyB
    have hBsub : B.1 ⊆ activeFacets (⊤ : Submodule ℝ (Fin m → ℝ)) m K ((dOf B).sol b₀) := by
      intro w hw
      refine Finset.mem_filter.mpr ⟨hBF hw, hBin, fun y hy => ?_⟩
      rw [(dOf B).dot_sol b₀ hw]
      exact le_support hK.isConvexBody.2.1 hy
    have hBeq : B.1 = activeFacets (⊤ : Submodule ℝ (Fin m → ℝ)) m K ((dOf B).sol b₀) :=
      Finset.eq_of_subset_of_card_le hBsub
        (by rw [hS _ hxext, (Finset.mem_filter.mp B.2).2.1])
    have hle : u ⬝ᵥ (dOf B).sol b₀ ≤ b₀ u := le_support hK.isConvexBody.2.1 hBin
    refine lt_of_le_of_ne hle fun heq => huNotB ?_
    rw [hBeq]
    refine Finset.mem_filter.mpr ⟨huF, hBin, fun y hy => ?_⟩
    rw [heq]
    exact le_support hK.isConvexBody.2.1 hy
  -- Choose a uniform `ε > 0` preserving `(1/2) K ⊆ Q(v) ⊆ 2 K`, strict slack on `ℬ_in`, and
  -- strict violation on `ℬ_out`.
  let margin : ℬ × (Fin m → ℝ) → ℝ := fun p =>
    if (dOf p.1).sol b₀ ∈ K then
      if p.2 ∈ F \ p.1.1 then
        (b₀ p.2 - p.2 ⬝ᵥ (dOf p.1).sol b₀) / ((dOf p.1).lipConst p.2 + 1)
      else 1
    else
      if b₀ p.2 < p.2 ⬝ᵥ (dOf p.1).sol b₀ then
        (p.2 ⬝ᵥ (dOf p.1).sol b₀ - b₀ p.2) / ((dOf p.1).lipConst p.2 + 1)
      else 1
  have hmargin_pos : ∀ p ∈ (Finset.univ : Finset ℬ) ×ˢ F, 0 < margin p := by
    intro p _
    dsimp only [margin]
    split_ifs with h1 h2 h3
    · exact div_pos (sub_pos.mpr (hIn_slack p.1 h1 p.2 h2))
        (by linarith [(dOf p.1).lipConst_nonneg p.2])
    · exact zero_lt_one
    · exact div_pos (sub_pos.mpr h3) (by linarith [(dOf p.1).lipConst_nonneg p.2])
    · exact zero_lt_one
  obtain ⟨ε₁, hε₁pos, hε₁lt⟩ := exists_pos_lt_forall F (fun u => b₀ u / 2)
    (fun u hu => half_pos (hb₀_pos u hu))
  obtain ⟨ε₂, hε₂pos, hε₂lt⟩ := exists_pos_lt_forall ((Finset.univ : Finset ℬ) ×ˢ F) margin
    hmargin_pos
  refine ⟨min ε₁ ε₂, lt_min hε₁pos hε₂pos, fun v hv => ?_⟩
  have hv₁ : ∀ u ∈ F, |v u| < b₀ u / 2 := fun u hu =>
    lt_of_lt_of_le (hv u hu) (min_le_left _ _) |>.trans (hε₁lt u hu)
  have hv₂ : ∀ p ∈ (Finset.univ : Finset ℬ) ×ˢ F, ∀ u ∈ F, |v u| < margin p := fun p hp u hu =>
    lt_of_lt_of_le (hv u hu) (min_le_right _ _) |>.trans (hε₂lt p hp)
  set ε_v : ℝ := min ε₁ ε₂ with hεv_def
  set b : (Fin m → ℝ) → ℝ := fun u => b₀ u + v u with hb_def
  set Q : Set (Fin m → ℝ) := {x : Fin m → ℝ | ∀ u ∈ F, u ⬝ᵥ x ≤ b u} with hQ_def
  -- (a) Sandwich `(1/2) K ⊆ Q ⊆ 2 K`, giving compactness, convexity, and `0 ∈ interior Q`.
  have hQ_sup : ((1 / 2 : ℝ) • K) ⊆ Q := by
    rintro _ ⟨x, hxK, rfl⟩ u huF
    have h1 := hv₁ u huF
    rw [abs_lt] at h1
    have hx : u ⬝ᵥ x ≤ b₀ u := le_support hK.isConvexBody.2.1 hxK
    rw [dotProduct_smul, smul_eq_mul]
    have hpos := hb₀_pos u huF
    dsimp only [b]
    nlinarith
  have hQ_sub : Q ⊆ ((2 : ℝ) • K) := by
    intro x hxQ
    refine ⟨(1 / 2 : ℝ) • x, ?_, by
      show (2 : ℝ) • ((1 / 2 : ℝ) • x) = x
      rw [smul_smul]; norm_num⟩
    rw [hKeq]
    intro u huF
    have h1 := hv₁ u huF
    rw [abs_lt] at h1
    have hx := hxQ u huF
    rw [dotProduct_smul, smul_eq_mul]
    have hpos := hb₀_pos u huF
    dsimp only [b] at hx
    nlinarith
  have hQclosed : IsClosed Q := by
    have heq : Q = ⋂ u ∈ F, {x : Fin m → ℝ | u ⬝ᵥ x ≤ b u} := by
      ext x; simp [Q]
    rw [heq]
    refine isClosed_biInter fun u _ => ?_
    have hc : Continuous fun x : Fin m → ℝ => u ⬝ᵥ x := by
      simp only [dotProduct]; fun_prop
    exact isClosed_le hc continuous_const
  have hQcpt : IsCompact Q := (hK.isConvexBody.2.1.smul (2 : ℝ)).of_isClosed_subset hQclosed hQ_sub
  have hQcvx : Convex ℝ Q := by
    intro x hx y hy a b' ha hb' hab u huF
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h1 : a * (u ⬝ᵥ x) ≤ a * b u := mul_le_mul_of_nonneg_left (hx u huF) ha
    have h2 : b' * (u ⬝ᵥ y) ≤ b' * b u := mul_le_mul_of_nonneg_left (hy u huF) hb'
    calc a * (u ⬝ᵥ x) + b' * (u ⬝ᵥ y) ≤ a * b u + b' * b u := add_le_add h1 h2
      _ = (a + b') * b u := by ring
      _ = b u := by rw [hab, one_mul]
  have hQ0 : (0 : Fin m → ℝ) ∈ interior Q := by
    have h0half : (0 : Fin m → ℝ) ∈ interior ((1 / 2 : ℝ) • K) := by
      let h : (Fin m → ℝ) ≃ₜ (Fin m → ℝ) := Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)
      have himg : h '' K = (1 / 2 : ℝ) • K := rfl
      rw [← himg, ← h.image_interior]
      exact ⟨0, h0, by simp [h]⟩
    exact interior_mono hQ_sup h0half
  -- (b) Strict slack preserved on `ℬ_in`, strict violation preserved on `ℬ_out`.
  have hQ_slack : ∀ B : ℬ, (dOf B).sol b₀ ∈ K →
      ∀ u ∈ F \ B.1, u ⬝ᵥ (dOf B).sol b < b u := by
    intro B hBin u hu
    have huF : u ∈ F := (Finset.mem_sdiff.mp hu).1
    have hBF : B.1 ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp B.2).1
    have hm_val : margin (B, u) = (b₀ u - u ⬝ᵥ (dOf B).sol b₀) / ((dOf B).lipConst u + 1) := by
      dsimp only [margin]
      simp only [hBin, ite_true, hu]
    have hbound : ∀ w ∈ B.1, |b w - b₀ w| ≤ ε_v := fun w hw => by
      have h1 : b w - b₀ w = v w := by simp [b]
      rw [h1]
      exact (hv w (hBF hw)).le
    have hlip := (dOf B).abs_dot_sol_sub_le b b₀ u hbound
    have hεlt : ε_v < margin (B, u) :=
      lt_of_le_of_lt (min_le_right _ _)
        (hε₂lt (B, u) (Finset.mem_product.mpr ⟨Finset.mem_univ _, huF⟩))
    rw [hm_val, lt_div_iff₀ (by linarith [(dOf B).lipConst_nonneg u])] at hεlt
    have hvlt : |v u| < ε_v := hv u huF
    have hdot : u ⬝ᵥ (dOf B).sol b - u ⬝ᵥ (dOf B).sol b₀ ≤ (dOf B).lipConst u * ε_v := by
      rw [← dotProduct_sub]
      exact (le_abs_self _).trans hlip
    have hvle : -(v u) ≤ ε_v := by linarith [(abs_lt.mp hvlt).1]
    dsimp only [b]
    linarith
  have hQ_out : ∀ B : ℬ, (dOf B).sol b₀ ∉ K → (dOf B).sol b ∉ Q := by
    intro B hBout hmem
    have hBF : B.1 ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp B.2).1
    rw [hKeq] at hBout
    simp only [Set.mem_ofPred_eq] at hBout
    push Not at hBout
    obtain ⟨u, huF, hviol⟩ := hBout
    have hm_val : margin (B, u) = (u ⬝ᵥ (dOf B).sol b₀ - b₀ u) / ((dOf B).lipConst u + 1) := by
      have hnotK : ¬(dOf B).sol b₀ ∈ K := by
        rw [hKeq]; simp only [Set.mem_ofPred_eq]; push Not; exact ⟨u, huF, hviol⟩
      dsimp only [margin]
      simp only [hnotK, ite_false, hviol, ite_true]
    have hbound : ∀ w ∈ B.1, |b w - b₀ w| ≤ ε_v := fun w hw => by
      have h1 : b w - b₀ w = v w := by simp [b]
      rw [h1]
      exact (hv w (hBF hw)).le
    have hlip := (dOf B).abs_dot_sol_sub_le b b₀ u hbound
    have hεlt : ε_v < margin (B, u) :=
      lt_of_le_of_lt (min_le_right _ _)
        (hε₂lt (B, u) (Finset.mem_product.mpr ⟨Finset.mem_univ _, huF⟩))
    rw [hm_val, lt_div_iff₀ (by linarith [(dOf B).lipConst_nonneg u])] at hεlt
    have hvlt : |v u| < ε_v := hv u huF
    have hdot : u ⬝ᵥ (dOf B).sol b₀ - u ⬝ᵥ (dOf B).sol b ≤ (dOf B).lipConst u * ε_v := by
      have h1 : u ⬝ᵥ (dOf B).sol b₀ - u ⬝ᵥ (dOf B).sol b = -(u ⬝ᵥ ((dOf B).sol b - (dOf B).sol b₀)) := by
        rw [dotProduct_sub]; ring
      rw [h1]
      exact (neg_le_abs _).trans hlip
    have hvle : v u ≤ ε_v := by linarith [(abs_lt.mp hvlt).2]
    have hle := hmem u huF
    dsimp only [b] at hle
    linarith
  -- (c) Extreme points of `Q` are exactly `{(dOf B).sol b | B ∈ ℬ_in}`, hence `Q` is a polytope!
  have hQ_ext_sub : Q.extremePoints ℝ ⊆
      ((Finset.univ : Finset ℬ).filter (fun B => (dOf B).sol b₀ ∈ K)).image
        (fun B => (dOf B).sol b) := by
    intro y hy
    have hQeq' : Q = {z : Fin m → ℝ | z - 0 ∈ (⊤ : Submodule ℝ (Fin m → ℝ)) ∧
        ∀ u ∈ F, u ⬝ᵥ z ≤ b u} := by ext z; simp [Q]
    have hspan := span_active_eq_of_mem_extremePoints (W := ⊤) (fun _ _ => Submodule.mem_top)
      b 0 (hQeq' ▸ hy)
    obtain ⟨B₀, hB₀sub, hB₀card, hB₀li⟩ := exists_subset_basis_of_span_top hspan
    have hB₀F : B₀ ⊆ F := hB₀sub.trans (Finset.filter_subset _ F)
    have hB₀mem : B₀ ∈ ℬ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB₀F, hB₀card, hB₀li⟩
    set B : ℬ := ⟨B₀, hB₀mem⟩
    have hyB : ∀ u ∈ B.1, u ⬝ᵥ y = b u := fun u hu => (Finset.mem_filter.mp (hB₀sub hu)).2
    have hyeq : y = (dOf B).sol b := (dOf B).eq_sol_of_forall_dot b hyB
    have hBin : (dOf B).sol b₀ ∈ K := by
      by_contra hBout
      exact hQ_out B hBout (hyeq ▸ hy.1)
    rw [Finset.coe_image, Set.mem_image]
    exact ⟨B, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBin⟩), hyeq.symm⟩
  have hQ_ext_fin : (Q.extremePoints ℝ).Finite :=
    (Finset.finite_toSet _).subset hQ_ext_sub
  have hQ_ext_ne : (Q.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcl := closure_convexHull_extremePoints hQcpt hQcvx
    rw [hemp, convexHull_empty, closure_empty] at hcl
    have h0Q : (0 : Fin m → ℝ) ∈ Q := interior_subset hQ0
    rw [← hcl] at h0Q
    exact h0Q
  have hQ_poly : IsPolytope Q := by
    refine ⟨Q.extremePoints ℝ, hQ_ext_fin, hQ_ext_ne, ?_⟩
    have hcl := closure_convexHull_extremePoints hQcpt hQcvx
    rw [(hQ_ext_fin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at hcl
    exact hcl.symm
  -- Also every extreme point of `K` comes from a `B ∈ ℬ_in`.
  have hK_ext_sub : ∀ x ∈ K.extremePoints ℝ, ∃ B : ℬ, (dOf B).sol b₀ = x := by
    intro x hx
    have hKeq' : K = {z : Fin m → ℝ | z - 0 ∈ (⊤ : Submodule ℝ (Fin m → ℝ)) ∧
        ∀ u ∈ F, u ⬝ᵥ z ≤ b₀ u} := by ext z; simp [hKeq]
    have hspan := span_active_eq_of_mem_extremePoints (W := ⊤) (fun _ _ => Submodule.mem_top)
      b₀ 0 (hKeq' ▸ hx)
    obtain ⟨B₀, hB₀sub, hB₀card, hB₀li⟩ := exists_subset_basis_of_span_top hspan
    have hB₀F : B₀ ⊆ F := hB₀sub.trans (Finset.filter_subset _ F)
    have hB₀mem : B₀ ∈ ℬ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB₀F, hB₀card, hB₀li⟩
    set B : ℬ := ⟨B₀, hB₀mem⟩
    have hxB : ∀ u ∈ B.1, u ⬝ᵥ x = b₀ u := fun u hu => (Finset.mem_filter.mp (hB₀sub hu)).2
    exact ⟨B, ((dOf B).eq_sol_of_forall_dot b₀ hxB).symm⟩
  -- (d) Strong isomorphism `Q ~ K`: for every `w ≠ 0`, pick an extreme point of `normalFace K w`,
  -- which is `(dOf B).sol b₀` for some `B ∈ ℬ_in`; `simple_vertex_normalCone_and_vectorSpan` gives
  -- the exact same `vectorSpan` for `normalFace K w` and `normalFace Q w`!
  have hQK_iso : StronglyIsomorphic Q K := by
    intro w _
    have hFne : (normalFace K w).Nonempty :=
      normalFace_nonempty hK.isConvexBody.2.1 hK.isConvexBody.1 w
    have hFpoly : IsPolytope (normalFace K w) := isPolytope_normalFace hK w
    have hFext_ne : ((normalFace K w).extremePoints ℝ).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hconv := convexHull_extremePoints_of_isPolytope hFpoly
      rw [hemp, convexHull_empty] at hconv
      obtain ⟨x, hx⟩ := hFne
      rw [← hconv] at hx
      exact hx
    obtain ⟨x, hxFext⟩ := hFext_ne
    have hxKext : x ∈ K.extremePoints ℝ := extremePoints_normalFace_subset w hxFext
    obtain ⟨B, hBx⟩ := hK_ext_sub x hxKext
    have hBF : B.1 ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp B.2).1
    have hBin : (dOf B).sol b₀ ∈ K := hBx.symm ▸ hxKext.1
    have hKdata := simple_vertex_normalCone_and_vectorSpan hBF (dOf B) b₀ (hIn_slack B hBin)
    have hQdata := simple_vertex_normalCone_and_vectorSpan hBF (dOf B) b (hQ_slack B hBin)
    have hxFw : (dOf B).sol b₀ ∈ normalFace K w := by
      rw [hBx]; exact hxFext.1
    have hcone_w : ∀ i : Fin m, 0 ≤ (dOf B).basis.repr w i := by
      have hxFw' : (dOf B).sol b₀ ∈ normalFace {z : Fin m → ℝ | ∀ u ∈ F, u ⬝ᵥ z ≤ b₀ u} w := by
        rwa [← hKeq]
      exact (hKdata.2.1 w).mp hxFw'
    have hyFw : (dOf B).sol b ∈ normalFace Q w := (hQdata.2.1 w).mpr hcone_w
    have hvK := hKdata.2.2 w (by rwa [← hKeq])
    have hvQ := hQdata.2.2 w hyFw
    rw [← hKeq] at hvK
    rw [hvQ, hvK]
  -- (e) Exact support values `support Q u = support K u + v u` for every `u ∈ F`.
  have hQfull : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin m → ℝ)) m Q := by
    refine ⟨hQ_poly, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
    exact (interior_nonempty_iff_finrank_vectorSpan hQ_poly.isConvexBody.2.2
      hQ_poly.isConvexBody.1).mp ⟨0, hQ0⟩
  have hFQ : facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m Q = F :=
    facetNormals_eq_of_stronglyIsomorphicIn (stronglyIsomorphicIn_top_iff.mpr hQK_iso) hQfull hKfull hm
  have hsupp : ∀ u ∈ F, support Q u = b₀ u + v u := by
    intro u huF
    have hFpoly := isPolytope_normalFace hK u
    have hFext_ne : ((normalFace K u).extremePoints ℝ).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hconv := convexHull_extremePoints_of_isPolytope hFpoly
      rw [hemp, convexHull_empty] at hconv
      obtain ⟨x, hx⟩ := normalFace_nonempty hK.isConvexBody.2.1 hK.isConvexBody.1 u
      rw [← hconv] at hx
      exact hx
    obtain ⟨x, hxFext⟩ := hFext_ne
    have hxKext : x ∈ K.extremePoints ℝ := extremePoints_normalFace_subset u hxFext
    obtain ⟨B, hBx⟩ := hK_ext_sub x hxKext
    have hBin : (dOf B).sol b₀ ∈ K := hBx.symm ▸ hxKext.1
    have huB : u ∈ B.1 := by
      by_contra huNotB
      have hlt := hIn_slack B hBin u (Finset.mem_sdiff.mpr ⟨huF, huNotB⟩)
      rw [hBx, support_eq_of_mem_normalFace hxFext.1] at hlt
      exact lt_irrefl _ hlt
    have hBF : B.1 ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp B.2).1
    have hyQ : (dOf B).sol b ∈ Q := (simple_vertex_normalCone_and_vectorSpan hBF (dOf B) b
      (hQ_slack B hBin)).1.1
    have hdot : u ⬝ᵥ (dOf B).sol b = b u := (dOf B).dot_sol b huB
    exact support_eq_of_isMax hyQ (fun z hz => (hz u huF).trans_eq hdot.symm) |>.trans hdot
  -- (f) Simplicity of `Q`.
  have hQ_simple : IsSimpleIn (⊤ : Submodule ℝ (Fin m → ℝ)) m Q := by
    intro y hy
    have hy_in := hQ_ext_sub hy
    rw [Finset.coe_image, Set.mem_image] at hy_in
    obtain ⟨B, hBmem, rfl⟩ := hy_in
    have hBin : (dOf B).sol b₀ ∈ K := (Finset.mem_filter.mp (Finset.mem_coe.mp hBmem)).2
    have hBF : B.1 ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp B.2).1
    have hact_eq : activeFacets (⊤ : Submodule ℝ (Fin m → ℝ)) m Q ((dOf B).sol b) = B.1 := by
      ext u
      simp only [activeFacets, hFQ, Finset.mem_filter]
      constructor
      · rintro ⟨huF, hmemF⟩
        by_contra huNotB
        have hlt := hQ_slack B hBin u (Finset.mem_sdiff.mpr ⟨huF, huNotB⟩)
        rw [support_eq_of_mem_normalFace hmemF, hsupp u huF] at hlt
        exact lt_irrefl _ hlt
      · intro huB
        refine ⟨hBF huB, hy.1, fun z hzQ => ?_⟩
        rw [(dOf B).dot_sol b huB]
        exact hzQ u (hBF huB)
    rw [hact_eq]
    exact (Finset.mem_filter.mp B.2).2.1
  exact ⟨Q, hQ_poly, hQ0, hQ_simple, hQK_iso, hsupp⟩

/-- **[CP22, Lemma 6.4] (general `m`-dimensional subspace `W ≤ ℝⁿ`)**: for any simple full
`m`-dimensional polytope `P` in `W` (`m ≥ 1`), there exists `ε > 0` such that every perturbation
`v : (Fin n → ℝ) → ℝ` with `|v u| < ε` on `facetNormals W m P` is realized as
`support Q u = support P u + v u` by a simple full polytope `Q` in `W` strongly isomorphic to `P`. -/
theorem exists_stronglyIsomorphicIn_support_add {n m : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {P : Set (Fin n → ℝ)} (hP : IsFullPolytopeIn W m P) (hm : 1 ≤ m) (hS : IsSimpleIn W m P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : (Fin n → ℝ) → ℝ,
      (∀ u ∈ facetNormals W m P, |v u| < ε) →
      ∃ Q : Set (Fin n → ℝ), IsFullPolytopeIn W m Q ∧ IsSimpleIn W m Q ∧
        StronglyIsomorphicIn W Q P ∧
        ∀ u ∈ facetNormals W m P, support Q u = support P u + v u := by
  -- Translate `P` so `0 ∈ relint_W(P)`, then transport via an orthonormal frame `f` of `W`.
  obtain ⟨p, hpP, hpint⟩ := exists_memRelInt hP
  set P0 : Set (Fin n → ℝ) := P + {-p} with hP0_def
  have hP0 : IsFullPolytopeIn W m P0 := hP.add_singleton (-p)
  have hP0S : IsSimpleIn W m P0 := (isSimpleIn_add_singleton hP hm (-p)).mpr hS
  have h0P0 : (0 : Fin n → ℝ) ∈ P0 := ⟨p, hpP, -p, rfl, add_neg_cancel p⟩
  have hP0subW : P0 ⊆ (W : Set (Fin n → ℝ)) := fun x hx => by
    have h := vsub_mem_vectorSpan ℝ hx h0P0
    rwa [vsub_eq_sub, sub_zero, hP0.2.1] at h
  have h0P0int : MemRelInt W hP0.2.2 P0 0 := by
    simpa [hP0_def] using memRelInt_add_singleton hP.2.2 hpint
  obtain ⟨f⟩ := exists_orthonormalFrame W hP0.2.2
  set K : Set (Fin m → ℝ) := f.coord '' P0 with hK_def
  have hKpoly : IsPolytope K := hP0.1.image f.coord
  have hK0 : (0 : Fin m → ℝ) ∈ interior K := by
    simpa [map_zero] using (memRelInt_iff_of_frame hP0.2.2 f).mp h0P0int
  have hKfull : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin m → ℝ)) m K := by
    refine ⟨hKpoly, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
    exact (interior_nonempty_iff_finrank_vectorSpan hKpoly.isConvexBody.2.2
      hKpoly.isConvexBody.1).mp ⟨0, hK0⟩
  have hP0inj : Set.InjOn f.coord P0 := fun a ha b hb hab =>
    f.coord_injOn (hP0subW ha) (hP0subW hb) hab
  -- `f.coord` gives a bijection between `facetNormals W m P0` and `facetNormals ⊤ m K`.
  have hFN_img : facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m K =
      (facetNormals W m P0).image f.coord := by
    ext z
    simp only [Finset.mem_image]
    constructor
    · intro hz
      have hzinfo := (mem_facetNormals hKfull hm).mp hz
      refine ⟨f.embed z, ?_, f.coord_embed z⟩
      rw [mem_facetNormals hP0 hm]
      refine ⟨f.embed_mem z, by rw [f.dot_embed]; exact hzinfo.2.1, ?_⟩
      have h1 := f.finrank_vectorSpan_coord
        ((vectorSpan_subset (normalFace_subset P0 (f.embed z))).trans hP0.2.1.le)
      rw [← f.normalFace_coord (f.embed_mem z) P0, f.coord_embed, ← hK_def, hzinfo.2.2] at h1
      exact h1.symm
    · rintro ⟨u, hu, rfl⟩
      have huinfo := (mem_facetNormals hP0 hm).mp hu
      rw [mem_facetNormals hKfull hm]
      refine ⟨Submodule.mem_top, by rw [f.dot_coord huinfo.1 u]; exact huinfo.2.1, ?_⟩
      rw [hK_def, f.normalFace_coord huinfo.1 P0,
        f.finrank_vectorSpan_coord ((vectorSpan_subset (normalFace_subset P0 u)).trans hP0.2.1.le)]
      exact huinfo.2.2
  -- Simplicity transfers from `P0` to `K`.
  have hKS : IsSimpleIn (⊤ : Submodule ℝ (Fin m → ℝ)) m K := by
    intro y hy
    rw [hK_def, extremePoints_image_of_injOn f.coord hP0.1.isConvexBody.2.2 hP0inj] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hact : activeFacets (⊤ : Submodule ℝ (Fin m → ℝ)) m K (f.coord x) =
        (activeFacets W m P0 x).image f.coord := by
      ext z
      simp only [activeFacets, hFN_img, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hfx⟩
        have huW : u ∈ W := ((mem_facetNormals hP0 hm).mp hu).1
        rw [hK_def, f.normalFace_coord huW P0] at hfx
        obtain ⟨x', hx'F, hx'eq⟩ := hfx
        have hxx' : x' = x := hP0inj ((normalFace_subset P0 u) hx'F) hx.1 hx'eq
        exact ⟨u, ⟨hu, hxx' ▸ hx'F⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hxF⟩, rfl⟩
        have huW : u ∈ W := ((mem_facetNormals hP0 hm).mp hu).1
        refine ⟨⟨u, hu, rfl⟩, ?_⟩
        rw [hK_def, f.normalFace_coord huW P0]
        exact ⟨x, hxF, rfl⟩
    rw [hact, Finset.card_image_of_injOn (s := activeFacets W m P0 x) (fun a ha b hb hab =>
      f.coord_injOn ((mem_facetNormals hP0 hm).mp (Finset.mem_filter.mp ha).1).1
        ((mem_facetNormals hP0 hm).mp (Finset.mem_filter.mp hb).1).1 hab)]
    exact hP0S x hx
  -- Apply Lemma 6.4 in `Fin m → ℝ`.
  obtain ⟨ε, hεpos, hpert⟩ := exists_stronglyIsomorphic_support_add_top hKpoly hK0 hm hKS
  refine ⟨ε, hεpos, fun v hv => ?_⟩
  let vK : (Fin m → ℝ) → ℝ := fun z => v (f.embed z)
  have hvK : ∀ z ∈ facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m K, |vK z| < ε := by
    intro z hz
    rw [hFN_img] at hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    have huW : u ∈ W := ((mem_facetNormals hP0 hm).mp hu).1
    have huP : u ∈ facetNormals W m P := by rwa [hP0_def, facetNormals_add_singleton hP hm (-p)] at hu
    dsimp only [vK]
    rw [f.embed_coord huW]
    exact hv u huP
  obtain ⟨QK, hQKpoly, hQK0, hQKS, hQKiso, hQKsupp⟩ := hpert vK hvK
  -- Pull `QK` back to `W` via `f.embed` and translate back by `+ p`.
  set Q0 : Set (Fin n → ℝ) := f.embed '' QK with hQ0_def
  set Q : Set (Fin n → ℝ) := Q0 + {p} with hQ_def
  have hQ0poly : IsPolytope Q0 := hQKpoly.image f.embed
  have hQ0subW : Q0 ⊆ (W : Set (Fin n → ℝ)) := by
    rintro _ ⟨y, _, rfl⟩; exact f.embed_mem y
  have hQ0coord : f.coord '' Q0 = QK := by
    ext y
    simp only [hQ0_def, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [f.coord_embed]
    · intro hy; exact ⟨f.embed y, ⟨y, hy, rfl⟩, f.coord_embed y⟩
  have hQ0span : vectorSpan ℝ Q0 = W := by
    have hle : vectorSpan ℝ Q0 ≤ W := vectorSpan_le hQ0subW
    have hfr := f.finrank_vectorSpan_coord hle
    rw [hQ0coord] at hfr
    have hQKdim : Module.finrank ℝ (vectorSpan ℝ QK) = m := by
      have h1 := (interior_nonempty_iff_finrank_vectorSpan hQKpoly.isConvexBody.2.2
        hQKpoly.isConvexBody.1).mp ⟨0, hQK0⟩
      rwa [finrank_fin_fun] at h1
    rw [hQKdim] at hfr
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hP0.2.2, ← hfr])
  have hQ0full : IsFullPolytopeIn W m Q0 := ⟨hQ0poly, hQ0span, hP0.2.2⟩
  have hQ0iso : StronglyIsomorphicIn W Q0 P0 := by
    rw [stronglyIsomorphicIn_iff_coord f hQ0full.2.1.le hP0.2.1.le, hQ0coord, ← hK_def]
    exact hQKiso
  have hQ0S : IsSimpleIn W m Q0 := by
    have hQ0inj : Set.InjOn f.coord Q0 := fun a ha b hb hab =>
      f.coord_injOn (hQ0subW ha) (hQ0subW hb) hab
    have hFNQ0 : facetNormals W m Q0 = facetNormals W m P0 :=
      facetNormals_eq_of_stronglyIsomorphicIn hQ0iso hQ0full hP0 hm
    have hFNQK : facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m QK =
        facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m K := by
      have hQKfull : IsFullPolytopeIn (⊤ : Submodule ℝ (Fin m → ℝ)) m QK := by
        refine ⟨hQKpoly, Submodule.eq_top_of_finrank_eq ?_, by rw [finrank_top, finrank_fin_fun]⟩
        exact (interior_nonempty_iff_finrank_vectorSpan hQKpoly.isConvexBody.2.2
          hQKpoly.isConvexBody.1).mp ⟨0, hQK0⟩
      exact facetNormals_eq_of_stronglyIsomorphicIn (stronglyIsomorphicIn_top_iff.mpr hQKiso)
        hQKfull hKfull hm
    intro x hx
    have hfx : f.coord x ∈ QK.extremePoints ℝ := by
      rw [← hQ0coord, extremePoints_image_of_injOn f.coord hQ0poly.isConvexBody.2.2 hQ0inj]
      exact ⟨x, hx, rfl⟩
    have hact : activeFacets (⊤ : Submodule ℝ (Fin m → ℝ)) m QK (f.coord x) =
        (activeFacets W m Q0 x).image f.coord := by
      ext z
      simp only [activeFacets, hFNQK, hFN_img, hFNQ0, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hfz⟩
        have huW : u ∈ W := ((mem_facetNormals hP0 hm).mp hu).1
        rw [← hQ0coord, f.normalFace_coord huW Q0] at hfz
        obtain ⟨x', hx'F, hx'eq⟩ := hfz
        have hxx' : x' = x := hQ0inj ((normalFace_subset Q0 u) hx'F) hx.1 hx'eq
        exact ⟨u, ⟨hu, hxx' ▸ hx'F⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hxF⟩, rfl⟩
        have huW : u ∈ W := ((mem_facetNormals hP0 hm).mp hu).1
        refine ⟨⟨u, hu, rfl⟩, ?_⟩
        rw [← hQ0coord, f.normalFace_coord huW Q0]
        exact ⟨x, hxF, rfl⟩
    have hcard := hQKS (f.coord x) hfx
    rw [hact, Finset.card_image_of_injOn (s := activeFacets W m Q0 x) (fun a ha b hb hab =>
      f.coord_injOn ((mem_facetNormals hQ0full hm).mp (Finset.mem_filter.mp ha).1).1
        ((mem_facetNormals hQ0full hm).mp (Finset.mem_filter.mp hb).1).1 hab)] at hcard
    exact hcard
  have hQfull : IsFullPolytopeIn W m Q := hQ0full.add_singleton p
  have hQS : IsSimpleIn W m Q := (isSimpleIn_add_singleton hQ0full hm p).mpr hQ0S
  have hQiso : StronglyIsomorphicIn W Q P := by
    have h1 := hQ0iso.add_singleton p p
    have hP0p : P0 + {p} = P := by
      ext x
      simp only [hP0_def, Set.mem_add, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨y, hy, _, rfl, rfl⟩, _, rfl, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨x + -p, ⟨x, hx, -p, rfl, rfl⟩, p, rfl, by abel⟩
    rwa [hP0p] at h1
  have hQsupp : ∀ u ∈ facetNormals W m P, support Q u = support P u + v u := by
    intro u huP
    have huP0 : u ∈ facetNormals W m P0 := by
      rwa [hP0_def, facetNormals_add_singleton hP hm (-p)]
    have huW : u ∈ W := ((mem_facetNormals hP0 hm).mp huP0).1
    have hfuK : f.coord u ∈ facetNormals (⊤ : Submodule ℝ (Fin m → ℝ)) m K := by
      rw [hFN_img]; exact Finset.mem_image_of_mem _ huP0
    have hsQK := hQKsupp (f.coord u) hfuK
    dsimp only [vK] at hsQK
    rw [f.embed_coord huW, ← hQ0coord, f.support_coord huW Q0,
      hK_def, f.support_coord huW P0] at hsQK
    rw [hQ_def, support_add_singleton hQ0poly.isConvexBody.2.1 hQ0poly.isConvexBody.1, hsQK,
      hP0_def, support_add_singleton hP.1.isConvexBody.2.1 hP.1.isConvexBody.1, dotProduct_neg]
    ring
  exact ⟨Q, hQfull, hQS, hQiso, hQsupp⟩

end Perturbation

end PosetSharedMiddle
