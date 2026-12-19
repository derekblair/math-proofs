import Mathlib

/-! # Order polytopes of finite relations

The order polytope of a relation `r` on a finite type `X` is the set of points of the unit cube
of `X → ℝ` whose coordinates respect `r`: `0 ≤ x v ≤ 1` for every label `v`, and `x u ≤ x v`
whenever `r u v`.  It is compact, so its indicator is integrable and its volume is finite; the
polytope depends only on the reflexive-transitive closure of `r`. -/

namespace HasseStarForest.OrderPolytope

open scoped ENNReal

open MeasureTheory Set

variable {X : Type*} [Fintype X]

/-- The order polytope of the relation `r`: the points of the unit cube of `X → ℝ` that respect
`r`. -/
def orderPolytope (r : X → X → Prop) : Set (X → ℝ) :=
  {x | (∀ v, x v ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v, r u v → x u ≤ x v}

omit [Fintype X] in
theorem mem_orderPolytope {r : X → X → Prop} {x : X → ℝ} :
    x ∈ orderPolytope r ↔ (∀ v, x v ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ u v, r u v → x u ≤ x v := Iff.rfl

omit [Fintype X] in
theorem orderPolytope_mono {r s : X → X → Prop} (h : ∀ u v, r u v → s u v) :
    orderPolytope s ⊆ orderPolytope r := fun _ hx => ⟨hx.1, fun u v huv => hx.2 u v (h u v huv)⟩

omit [Fintype X] in
/-- The order polytope depends only on the reflexive-transitive closure of the relation. -/
theorem orderPolytope_reflTransGen (r : X → X → Prop) :
    orderPolytope (Relation.ReflTransGen r) = orderPolytope r := by
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨hx.1, fun u v huv => hx.2 u v (Relation.ReflTransGen.single huv)⟩
  · intro x hx
    refine ⟨hx.1, fun u v huv => ?_⟩
    induction huv with
    | refl => exact le_refl _
    | tail _ hgen ih => exact le_trans ih (hx.2 _ _ hgen)

omit [Fintype X] in
theorem isClosed_orderPolytope (r : X → X → Prop) : IsClosed (orderPolytope r) := by
  have h1 : {x : X → ℝ | ∀ v, x v ∈ Set.Icc (0 : ℝ) 1}
      = Set.pi Set.univ (fun _ : X => Set.Icc (0 : ℝ) 1) := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_pi]
    simp only [Set.mem_univ, forall_true_left]
  have h2 : {x : X → ℝ | ∀ u v, r u v → x u ≤ x v}
      = ⋂ p : X × X, {x : X → ℝ | r p.1 p.2 → x p.1 ≤ x p.2} := by
    ext x
    simp
  have hc2 : IsClosed {x : X → ℝ | ∀ u v, r u v → x u ≤ x v} := by
    rw [h2]
    apply isClosed_iInter
    rintro ⟨u, v⟩
    by_cases h : r u v
    · simp only [h, true_implies]
      exact isClosed_le (f := fun x : X → ℝ => x u) (g := fun x : X → ℝ => x v)
        (continuous_apply u) (continuous_apply v)
    · simp [h]
  have hc1 : IsClosed {x : X → ℝ | ∀ v, x v ∈ Set.Icc (0 : ℝ) 1} := by
    rw [h1]
    exact isClosed_set_pi fun _ _ => isClosed_Icc
  unfold orderPolytope
  exact hc1.inter hc2

theorem measurableSet_orderPolytope (r : X → X → Prop) : MeasurableSet (orderPolytope r) :=
  (isClosed_orderPolytope r).measurableSet

omit [Fintype X] in
theorem orderPolytope_subset_pi (r : X → X → Prop) :
    orderPolytope r ⊆ Set.pi Set.univ (fun _ : X => Set.Icc (0 : ℝ) 1) := fun _ hx i _ => hx.1 i

omit [Fintype X] in
/-- The order polytope is compact. -/
theorem isCompact_orderPolytope (r : X → X → Prop) : IsCompact (orderPolytope r) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_orderPolytope r)
    (orderPolytope_subset_pi r)

/-- Its indicator is integrable. -/
theorem integrable_indicator_orderPolytope (r : X → X → Prop) :
    Integrable (Set.indicator (orderPolytope r) (fun _ => (1 : ℝ))) volume := by
  refine (Measure.integrableOn_of_bounded (IsCompact.measure_ne_top (isCompact_orderPolytope r))
    aestronglyMeasurable_const (M := 1) ?_).integrable_indicator (measurableSet_orderPolytope r)
  exact MeasureTheory.ae_of_all _ fun _ => by simp

theorem volume_orderPolytope_ne_top (r : X → X → Prop) : volume (orderPolytope r) ≠ ∞ :=
  IsCompact.measure_ne_top (isCompact_orderPolytope r)

/-- The volume of the order polytope is the integral of its indicator. -/
theorem volume_orderPolytope (r : X → X → Prop) :
    volume (orderPolytope r)
      = ENNReal.ofReal (∫ x, Set.indicator (orderPolytope r) (fun _ => (1 : ℝ)) x ∂volume) := by
  have h : (∫ x, Set.indicator (orderPolytope r) (fun _ => (1 : ℝ)) x ∂volume)
      = (volume (orderPolytope r)).toReal :=
    (MeasureTheory.integral_indicator_const (1 : ℝ) (measurableSet_orderPolytope r)).trans
      (by rw [measureReal_def, smul_eq_mul, mul_one])
  rw [h, ENNReal.ofReal_toReal (volume_orderPolytope_ne_top r)]

end HasseStarForest.OrderPolytope
