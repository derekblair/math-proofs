import MathProofs.HasseStarForest.OrderedIntegral

/-! # Integrals over fibered regions of a finite product

Measure-theoretic facts, independent of posets, used in
`MathProofs.HasseStarForest.OraclePolytope` to evaluate the volume of an order polytope by
integrating out one class of coordinates after another.  All measures are Lebesgue measure
`volume`, a finite product of copies of it on a function space.

* `integral_prod_pi`: on `Y × (ι → ℝ)` with `ι` finite, Fubini's theorem turns the integral of a
  function that factors as `g y * ∏ i, f i y (w i)` into `∫ y, g y * ∏ i, ∫ t, f i y t`, and
  `integrable_prod_pi` carries integrability from the product to that closed form.
* `integral_indicator_Icc_mul_pow`: `∫ t in Icc a b, t ^ n = (b ^ (n + 1) - a ^ (n + 1)) / (n + 1)`
  for `a ≤ b`, with the interval carried by an indicator; `integral_indicator_Icc_one` is the
  case `n = 0`.
* `fibProd S T`, the points `(y, w)` with `y ∈ S` and `w i ∈ T y i` for every `i`: its indicator
  factors (`indicator_fibProd`) and the integral over its fibers is explicit
  (`integral_fibProd_fiber`).
* `integrable_indicator_of_ne_top`: the indicator of a measurable set of finite measure is
  integrable.
* `orderedSimplex K y`, the closed simplex `{0 ≤ x 0 ≤ ⋯ ≤ x (K-1) ≤ y}` of `Fin K → ℝ`, and
  `integral_orderedSimplex`: the Lebesgue integral of a continuous function over it is the
  iterated interval integral `OrderedIntegral.iterIntegral`. -/

namespace HasseStarForest.FiberedIntegral

open scoped BigOperators ENNReal

open MeasureTheory Set

/-! ### Fubini for a product of fiber functions -/

section Prod

variable {Y : Type*} {ι : Type*} [Fintype ι]

/-- On `ι → ℝ`, a product of one-coordinate functions integrates to the product of their
integrals. -/
theorem integral_prod_pi_pointwise (g : Y → ℝ) (f : ι → Y → ℝ → ℝ) (y : Y) :
    (∫ w : ι → ℝ, g y * ∏ i, f i y (w i) ∂volume) = g y * ∏ i, ∫ t, f i y t ∂volume := by
  rw [MeasureTheory.integral_const_mul,
    show (volume : Measure (ι → ℝ)) = Measure.pi (fun _ => volume) from rfl,
    MeasureTheory.integral_fintype_prod_eq_prod]

/-- The inner integral of a function that factors through the coordinates. -/
theorem inner_eq (F : Y × (ι → ℝ) → ℝ) (g : Y → ℝ) (f : ι → Y → ℝ → ℝ)
    (hFeq : ∀ p, F p = g p.1 * ∏ i, f i p.1 (p.2 i)) (y : Y) :
    (∫ w : ι → ℝ, F (y, w) ∂volume) = g y * ∏ i, ∫ t, f i y t ∂volume := by
  rw [show (fun w : ι → ℝ => F (y, w)) = fun w => g y * ∏ i, f i y (w i) from
    funext fun w => hFeq (y, w)]
  exact integral_prod_pi_pointwise g f y

variable [MeasurableSpace Y] {ν : Measure Y}

/-- On `Y × (ι → ℝ)`, the integral of a function that factors as `g y * ∏ i, f i y (w i)` is the
integral over `Y` of `g y` times the product of the one-dimensional integrals of the `f i y`. -/
theorem integral_prod_pi [SigmaFinite ν] (F : Y × (ι → ℝ) → ℝ) (g : Y → ℝ) (f : ι → Y → ℝ → ℝ)
    (hFeq : ∀ p, F p = g p.1 * ∏ i, f i p.1 (p.2 i)) (hF : Integrable F (ν.prod volume)) :
    (∫ p, F p ∂ν.prod volume) = ∫ y, g y * ∏ i, ∫ t, f i y t ∂volume ∂ν := by
  rw [MeasureTheory.integral_prod F hF]
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun y => ?_)
  exact inner_eq F g f hFeq y

/-- Integrability of the product integral passes to its closed form. -/
theorem integrable_prod_pi [SigmaFinite ν] (F : Y × (ι → ℝ) → ℝ) (g : Y → ℝ)
    (f : ι → Y → ℝ → ℝ) (hFeq : ∀ p, F p = g p.1 * ∏ i, f i p.1 (p.2 i))
    (hF : Integrable F (ν.prod volume)) :
    Integrable (fun y => g y * ∏ i, ∫ t, f i y t ∂volume) ν := by
  have e : (fun y : Y => g y * ∏ i, ∫ t, f i y t ∂volume)
      = fun y => ∫ w : ι → ℝ, F (y, w) ∂volume := funext fun y => (inner_eq F g f hFeq y).symm
  rw [e]
  exact hF.integral_prod_left

/-- A measure-preserving measurable equivalence preserves the volume of measurable sets. -/
theorem _root_.MeasureTheory.MeasurePreserving.volume_image {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    (e : α ≃ᵐ β) (h : MeasurePreserving e volume volume) {s : Set α} (hs : MeasurableSet s) :
    volume (e '' s) = volume s := by
  rw [MeasurableEquiv.image_eq_preimage_symm,
    ← Measure.map_apply_of_aemeasurable (e.symm.measurable.aemeasurable) hs, h.symm.map_eq]

end Prod

/-! ### One-dimensional integrals over a closed interval -/

/-- The monomial integral over a closed interval, for an ordered interval, with the interval
carried by an indicator. -/
theorem integral_indicator_Icc_mul_pow (a b : ℝ) (n : ℕ) (hab : a ≤ b) :
    (∫ t, Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) t * t ^ n ∂volume)
      = (b ^ (n + 1) - a ^ (n + 1)) / ((n : ℝ) + 1) := by
  have h : (fun t => Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) t * t ^ n)
      = fun t => Set.indicator (Set.Icc a b) (fun t => t ^ n) t := by
    funext t
    by_cases ht : t ∈ Set.Icc a b <;> simp [ht]
  rw [h, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact integral_pow n

/-- The integral of the unit indicator of an ordered interval is its length. -/
theorem integral_indicator_Icc_one (a b : ℝ) (hab : a ≤ b) :
    (∫ t, Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) t ∂volume) = b - a := by
  have h : (∫ t, Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) t ∂volume)
      = (volume (Set.Icc a b)).toReal :=
    (MeasureTheory.integral_indicator_const (1 : ℝ) measurableSet_Icc).trans
      (by rw [measureReal_def, smul_eq_mul, mul_one])
  rw [h, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]

/-- The unit indicator distributes over a product. -/
theorem indicator_one_mul {α : Type*} (s : Set α) (f : α → ℝ) (a : α) :
    Set.indicator s (fun _ => (1 : ℝ)) a * f a = Set.indicator s f a := by
  by_cases h : a ∈ s <;> simp [h]

/-- The integral of the unit indicator of a measurable set is the real volume of the set. -/
theorem integral_indicator_one {T : Type*} [MeasurableSpace T] {μ : Measure T} (S : Set T)
    (hS : MeasurableSet S) :
    (∫ x, Set.indicator S (fun _ => (1 : ℝ)) x ∂μ) = (μ S).toReal := by
  rw [MeasureTheory.integral_indicator_const (1 : ℝ) hS, measureReal_def]
  simp

/-- The volume of a measurable set of finite volume is `ENNReal.ofReal` the integral of its unit
indicator. -/
theorem volume_eq_ofReal_integral_indicator {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {S : Set T} (hS : MeasurableSet S) (h : μ S ≠ ∞) :
    μ S = ENNReal.ofReal (∫ x, Set.indicator S (fun _ => (1 : ℝ)) x ∂μ) := by
  rw [integral_indicator_one S hS, ENNReal.ofReal_toReal h]

/-- The indicator of a measurable set of finite measure is integrable. -/
theorem integrable_indicator_of_ne_top {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {S : Set T} (hS : MeasurableSet S) (h : μ S ≠ ∞) :
    Integrable (Set.indicator S (fun _ => (1 : ℝ))) μ :=
  (Measure.integrableOn_of_bounded h aestronglyMeasurable_const (M := 1)
    (MeasureTheory.ae_of_all _ fun _ => by simp)).integrable_indicator hS

/-! ### Fibered products -/

section FibProd

variable {Y : Type*} {ι : Type*} [Fintype ι]

/-- The fibered product of a set `S` with a family of fiber sets `T y i`: the points `(y, w)`
with `y ∈ S` and `w i ∈ T y i` for every `i`. -/
def fibProd (S : Set Y) (T : Y → ι → Set ℝ) : Set (Y × (ι → ℝ)) :=
  {p | p.1 ∈ S ∧ ∀ i, p.2 i ∈ T p.1 i}

omit [Fintype ι] in
theorem mem_fibProd {S : Set Y} {T : Y → ι → Set ℝ} {p : Y × (ι → ℝ)} :
    p ∈ fibProd S T ↔ p.1 ∈ S ∧ ∀ i, p.2 i ∈ T p.1 i := Iff.rfl

/-- The indicator of a fibered product is the product of the indicators of its fibers. -/
theorem indicator_fibProd {S : Set Y} {T : Y → ι → Set ℝ} (p : Y × (ι → ℝ)) :
    Set.indicator (fibProd S T) (fun _ => (1 : ℝ)) p
      = Set.indicator S (fun _ => (1 : ℝ)) p.1
        * ∏ i, Set.indicator (T p.1 i) (fun _ => (1 : ℝ)) (p.2 i) := by
  by_cases hS : p.1 ∈ S
  · by_cases hT : ∀ i, p.2 i ∈ T p.1 i
    · rw [Set.indicator_of_mem (s := fibProd S T) ⟨hS, hT⟩ _, Set.indicator_of_mem hS _,
        Finset.prod_eq_one fun i _ => Set.indicator_of_mem (hT i) _, one_mul]
    · push Not at hT
      obtain ⟨i, hi⟩ := hT
      rw [Set.indicator_of_notMem (s := fibProd S T) (fun h => hi (h.2 i)) _,
        Set.indicator_of_mem hS _,
        Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _), mul_zero]
  · rw [Set.indicator_of_notMem (fun h => hS h.1) _, Set.indicator_of_notMem hS _, zero_mul]

/-- For a fixed outer coordinate, the integral over the fibers of a fibered product is the
product of the one-dimensional integrals. -/
theorem integral_fibProd_fiber (S : Set Y) (T : Y → ι → Set ℝ) (y : Y) :
    (∫ w : ι → ℝ, Set.indicator (fibProd S T) (fun _ => (1 : ℝ)) (y, w) ∂volume)
      = Set.indicator S (fun _ => (1 : ℝ)) y
        * ∏ i, ∫ t, Set.indicator (T y i) (fun _ => (1 : ℝ)) t ∂volume := by
  rw [show (fun w : ι → ℝ => Set.indicator (fibProd S T) (fun _ => (1 : ℝ)) (y, w))
      = fun w => Set.indicator S (fun _ => (1 : ℝ)) y
        * ∏ i, Set.indicator (T y i) (fun _ => (1 : ℝ)) (w i) from
    funext fun w => indicator_fibProd (y, w)]
  exact integral_prod_pi_pointwise (Set.indicator S (fun _ => (1 : ℝ)))
    (fun i _ t => Set.indicator (T y i) (fun _ => (1 : ℝ)) t) y

end FibProd

/-! ### The ordered simplex -/

/-- The closed ordered simplex `{x | 0 ≤ x 0 ≤ ⋯ ≤ x (K-1) ≤ y}` of `Fin K → ℝ`. -/
def orderedSimplex (K : ℕ) (y : ℝ) : Set (Fin K → ℝ) :=
  {x | Monotone x} ∩ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) y)

theorem mem_orderedSimplex {K : ℕ} {y : ℝ} {x : Fin K → ℝ} :
    x ∈ orderedSimplex K y ↔ Monotone x ∧ ∀ i, x i ∈ Set.Icc 0 y := by
  rw [orderedSimplex, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi]
  simp only [Set.mem_univ, forall_true_left]

theorem orderedSimplex_zero (y : ℝ) : orderedSimplex 0 y = Set.univ := by
  ext x
  rw [mem_orderedSimplex]
  exact iff_of_true
    ⟨fun a b _ => (Subsingleton.elim a b : a = b) ▸ (le_rfl : x a ≤ x a), fun i => isEmptyElim i⟩
    trivial

theorem isClosed_orderedSimplex (K : ℕ) (y : ℝ) : IsClosed (orderedSimplex K y) :=
  isClosed_monotone.inter (isClosed_set_pi fun _ _ => isClosed_Icc)

theorem measurableSet_orderedSimplex (K : ℕ) (y : ℝ) : MeasurableSet (orderedSimplex K y) :=
  (isClosed_orderedSimplex K y).measurableSet

/-- The ordered simplex is compact. -/
theorem isCompact_orderedSimplex (K : ℕ) (y : ℝ) : IsCompact (orderedSimplex K y) :=
  (isCompact_univ_pi fun _ : Fin K => isCompact_Icc).of_isClosed_subset
    (isClosed_orderedSimplex K y) fun _ hx i _ => hx.2 i trivial



/-- Every coordinate of a point of the ordered simplex lies in `Icc 0 y`. -/
theorem orderedSimplex_subset_Icc {K : ℕ} {y : ℝ} {x : Fin K → ℝ} (hx : x ∈ orderedSimplex K y)
    {i : Fin K} : x i ∈ Set.Icc 0 y := hx.2 i trivial

/-- An index below the last one is the successor of an index of `Fin K`. -/
theorem eq_castSucc_of_lt_last {K : ℕ} {i : Fin (K + 1)} (h : i < Fin.last K) :
    ∃ i' : Fin K, i = Fin.castSucc i' :=
  ⟨⟨i, Fin.lt_def.mp h⟩, by ext; simp⟩

/-- Passing to `Fin (K + 1)`: the last coordinate is free in `Icc 0 y` and the others form a
point of the ordered simplex up to it. -/
theorem mem_orderedSimplex_snoc {K : ℕ} {y : ℝ} {x : Fin K → ℝ} {s : ℝ} :
    Fin.snoc x s ∈ orderedSimplex (K + 1) y ↔ x ∈ orderedSimplex K s ∧ s ∈ Set.Icc 0 y := by
  rw [mem_orderedSimplex, mem_orderedSimplex]
  constructor
  · rintro ⟨hmono, hrange⟩
    have hi : ∀ i : Fin K, x i ∈ Set.Icc 0 y := fun i => by
      have h := hrange (Fin.castSucc i)
      rw [Fin.snoc_castSucc] at h
      exact h
    have hs : s ∈ Set.Icc 0 y := by
      have h := hrange (Fin.last K)
      rw [Fin.snoc_last] at h
      exact h
    refine ⟨⟨fun a b hab => ?_, fun i => ⟨(hi i).1, ?_⟩⟩, hs⟩
    · have h := hmono (Fin.castSucc_le_castSucc_iff.2 hab)
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
      exact h
    · have h := hmono (Fin.castSucc i).le_last
      rw [Fin.snoc_castSucc, Fin.snoc_last] at h
      exact h
  · rintro ⟨⟨hmono, hrange⟩, hs⟩
    refine ⟨fun a b hab => ?_, fun i => ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', hb⟩ | hb
      · obtain rfl : b = Fin.castSucc b' := hb
        have hlt : a < Fin.last K := lt_of_le_of_lt hab (Fin.castSucc_lt_last b')
        obtain ⟨a', rfl⟩ := eq_castSucc_of_lt_last hlt
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hmono (Fin.castSucc_le_castSucc_iff.1 hab)
      · obtain rfl : b = Fin.last K := hb
        rw [Fin.snoc_last]
        rcases Fin.eq_castSucc_or_eq_last a with ⟨a', ha⟩ | ha
        · obtain rfl : a = Fin.castSucc a' := ha
          rw [Fin.snoc_castSucc]
          exact (hrange a').2
        · obtain rfl : a = Fin.last K := ha
          rw [Fin.snoc_last]
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', hi⟩ | hi
      · obtain rfl : i = Fin.castSucc i' := hi
        rw [Fin.snoc_castSucc]
        exact ⟨(hrange i').1, (hrange i').2.trans hs.2⟩
      · obtain rfl : i = Fin.last K := hi
        rw [Fin.snoc_last]
        exact hs

/-- The last coordinate of a point of the ordered simplex in `Fin (K + 1)` splits off: the
measurable equivalence behind this step. -/
theorem piFinSuccAbove_last_symm (K : ℕ) (p : ℝ × (Fin K → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) (Fin.last K)).symm p
      = Fin.snoc p.2 p.1 := by
  obtain ⟨s, x⟩ := p
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [Fin.insertNthEquiv_last]
  rfl

/-- The Lebesgue integral of a continuous function over the ordered simplex is the iterated
interval integral `iterIntegral`. -/
theorem integral_orderedSimplex {K : ℕ} {g : (Fin K → ℝ) → ℝ} (hg : Continuous g) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (∫ x, Set.indicator (orderedSimplex K y) g x ∂volume)
      = OrderedIntegral.iterIntegral K g y := by
  -- a continuous function is bounded on the unit box
  obtain ⟨C, hC⟩ : ∃ C, ∀ x : Fin K → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → |g x| ≤ C := by
    have hkc : IsCompact (Set.pi Set.univ (fun _ : Fin K => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi fun i => isCompact_Icc
    obtain ⟨C, hC⟩ := hkc.bddAbove_image hg.abs.continuousOn
    exact ⟨C, fun x hx => hC ⟨x, fun i _ => hx i, rfl⟩⟩
  suffices ∀ (K : ℕ) (g : (Fin K → ℝ) → ℝ) (C : ℝ), Continuous g →
      (∀ x : Fin K → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → |g x| ≤ C) → ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      (∫ x, Set.indicator (orderedSimplex K y) g x ∂volume)
        = OrderedIntegral.iterIntegral K g y by
    exact this K g C hg hC y hy0 hy1
  intro K
  induction K with
  | zero =>
      intro g C hg hC y hy0 hy1
      rw [orderedSimplex_zero, Set.indicator_univ,
        show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ : Fin 0 => volume) from rfl,
        Measure.pi_of_empty, MeasureTheory.integral_dirac, OrderedIntegral.iterIntegral_zero]
      exact congrArg g (Subsingleton.elim _ _)
  | succ K ih =>
      intro g C hg hC y hy0 hy1
      -- the last coordinate splits off
      have hcont : Continuous (fun p : ℝ × (Fin K → ℝ) => (Fin.snoc p.2 p.1 : Fin (K + 1) → ℝ)) :=
        continuous_snd.finSnoc (A := fun _ : Fin (K + 1) => ℝ) continuous_fst
      -- the transported region is a closed subset of a compact box
      have hclosed : IsClosed
          ((fun p : ℝ × (Fin K → ℝ) => Fin.snoc p.2 p.1) ⁻¹' orderedSimplex (K + 1) y) :=
        (isClosed_orderedSimplex _ _).preimage hcont
      have hsub : ((fun p : ℝ × (Fin K → ℝ) => Fin.snoc p.2 p.1) ⁻¹' orderedSimplex (K + 1) y)
          ⊆ Set.Icc 0 y ×ˢ Set.pi Set.univ (fun _ : Fin K => Set.Icc (0 : ℝ) y) := by
        rintro ⟨s, x⟩ hp
        have hp' := Set.mem_preimage.mp hp
        rw [Set.mem_prod]
        have hs : s ∈ Set.Icc 0 y := by
          have h := hp'.2 (Fin.last K) trivial
          rw [Fin.snoc_last] at h
          exact h
        refine ⟨hs, fun i _ => ?_⟩
        have h := hp'.2 (Fin.castSucc i) trivial
        rw [Fin.snoc_castSucc] at h
        exact h
      have hcompact := (isCompact_Icc.prod (isCompact_univ_pi fun i => isCompact_Icc)).of_isClosed_subset
        hclosed hsub
      have hbound : ∀ p : ℝ × (Fin K → ℝ),
          (Fin.snoc p.2 p.1 : Fin (K + 1) → ℝ) ∈ orderedSimplex (K + 1) y →
            ∀ i, (Fin.snoc p.2 p.1 : Fin (K + 1) → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
        intro p hp i
        obtain ⟨h1, h2⟩ := (mem_orderedSimplex.1 hp).2 i
        exact ⟨h1, h2.trans hy1⟩
      have hF : Integrable
          (fun p : ℝ × (Fin K → ℝ) =>
            Set.indicator (orderedSimplex (K + 1) y) (fun q => g q) (Fin.snoc p.2 p.1))
          (volume.prod volume) := by
        have h1 : IntegrableOn (fun p : ℝ × (Fin K → ℝ) => g (Fin.snoc p.2 p.1))
            ((fun p : ℝ × (Fin K → ℝ) => Fin.snoc p.2 p.1) ⁻¹' orderedSimplex (K + 1) y)
            (volume.prod volume) := by
          refine Measure.integrableOn_of_bounded (IsCompact.measure_ne_top hcompact)
            (hg.comp hcont).aestronglyMeasurable (M := C) ?_
          filter_upwards [MeasureTheory.ae_restrict_mem hclosed.measurableSet] with p hp
          have hp' := Set.mem_preimage.mp hp
          simpa using hC _ (hbound _ hp')
        have h2 : (fun p : ℝ × (Fin K → ℝ) =>
              Set.indicator (orderedSimplex (K + 1) y) (fun q => g q) (Fin.snoc p.2 p.1))
            = Set.indicator
              ((fun p : ℝ × (Fin K → ℝ) => Fin.snoc p.2 p.1) ⁻¹' orderedSimplex (K + 1) y)
              (fun p : ℝ × (Fin K → ℝ) => g (Fin.snoc p.2 p.1)) := by
          funext p
          simp only [Set.indicator]
          rfl
        rw [h2]
        exact h1.integrable_indicator hclosed.measurableSet
      -- transport, then Fubini
      have htrans : (∫ q : Fin (K + 1) → ℝ,
            Set.indicator (orderedSimplex (K + 1) y) (fun q => g q) q ∂volume)
          = ∫ p : ℝ × (Fin K → ℝ),
            Set.indicator (orderedSimplex (K + 1) y) (fun q => g q) (Fin.snoc p.2 p.1)
            ∂volume := by
        rw [show (volume : Measure (ℝ × (Fin K → ℝ))) = volume.prod volume from rfl,
          ← ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (K + 1) => ℝ)
            (Fin.last K)).symm).integral_comp
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) (Fin.last K)).symm.measurableEmbedding]
        congr 1
        funext p
        rw [piFinSuccAbove_last_symm]
      rw [htrans, show (volume : Measure (ℝ × (Fin K → ℝ))) = volume.prod volume from rfl,
        MeasureTheory.integral_prod _ hF]
      rw [show OrderedIntegral.iterIntegral (K + 1) g y
          = ∫ s in (0 : ℝ)..y, OrderedIntegral.iterIntegral K (fun x => g (Fin.snoc x s)) s from
        OrderedIntegral.iterIntegral_succ ..,
        intervalIntegral.integral_of_le hy0,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun s => ?_)
      by_cases hs : s ∈ Set.Icc 0 y
      · have hinner : (fun x : Fin K → ℝ =>
              Set.indicator (orderedSimplex (K + 1) y) (fun q => g q) (Fin.snoc x s))
            = fun x => Set.indicator (Set.Icc 0 y) (fun _ => (1 : ℝ)) s *
              (Set.indicator (orderedSimplex K s) (fun q => g (Fin.snoc q s)) x) := by
          funext x
          by_cases hx : x ∈ orderedSimplex K s
          · rw [Set.indicator_of_mem (mem_orderedSimplex_snoc.2 ⟨hx, hs⟩) _,
              Set.indicator_of_mem hs _, Set.indicator_of_mem hx _, one_mul]
          · rw [Set.indicator_of_notMem (fun h => hx (mem_orderedSimplex_snoc.1 h).1) _,
              Set.indicator_of_notMem hx _, mul_zero]
        have hgc : ∀ x : Fin K → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → |g (Fin.snoc x s)| ≤ C := by
          intro x hx
          refine hC _ fun i => ?_
          rcases Fin.eq_castSucc_or_eq_last i with ⟨i', hi⟩ | hi
          · obtain rfl : i = Fin.castSucc i' := hi
            simpa using hx i'
          · obtain rfl : i = Fin.last K := hi
            simpa using ⟨hs.1, hs.2.trans hy1⟩
        show (∫ x : Fin K → ℝ,
            Set.indicator (orderedSimplex (K + 1) y) (fun q => g q) (Fin.snoc x s) ∂volume) = _
        rw [hinner, MeasureTheory.integral_const_mul, Set.indicator_of_mem hs _, one_mul,
          Set.indicator_of_mem hs _]
        have hgs : Continuous (fun x : Fin K → ℝ => g (Fin.snoc x s)) :=
          hg.comp (continuous_id.finSnoc (A := fun _ : Fin (K + 1) => ℝ) continuous_const)
        exact ih _ C hgs hgc s hs.1 (hs.2.trans hy1)
      · have h0 : ∀ x : Fin K → ℝ,
            Set.indicator (orderedSimplex (K + 1) y) (fun q => g q) (Fin.snoc x s) = 0 := by
          intro x
          exact Set.indicator_of_notMem (fun h => hs (mem_orderedSimplex_snoc.1 h).2) _
        simp only [h0, integral_zero, Set.indicator_of_notMem hs _]

/-- The closed ordered simplex in `Fin K → ℝ` has volume `1 / K!`. -/
theorem volume_orderedSimplex (K : ℕ) :
    volume (orderedSimplex K 1) = ENNReal.ofReal (((K.factorial : ℕ) : ℝ)⁻¹) := by
  refine (volume_eq_ofReal_integral_indicator (measurableSet_orderedSimplex K 1) ?_).trans ?_
  · exact ne_of_lt (isCompact_orderedSimplex K 1).measure_lt_top
  · congr 1
    rw [← OrderedIntegral.iterIntegral_one K,
      ← integral_orderedSimplex (g := fun _ => (1 : ℝ)) continuous_const (by norm_num) (by norm_num)]

end HasseStarForest.FiberedIntegral
