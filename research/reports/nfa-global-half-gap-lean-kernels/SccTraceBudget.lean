import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

open scoped BigOperators

namespace SccTraceBudget

/-- Finite traces pick boundary states. Their fixed caps/gaps contribute `cap`;
each variable block contributes a local count depending only on its exponent.
Steps outside the recorded crossing set have invariant local counts at all
positive exponents. -/
structure Model (D : ℕ) (Trace : Type*) where
  cap : Trace → ℕ
  count : Trace → Fin D → ℕ → ℕ
  crossSet : Trace → Finset (Fin D)
  noncrossingInvariant : ∀ (t : Trace) (i : Fin D),
    i ∉ crossSet t → ∀ x y : ℕ, 0 < x → 0 < y → count t i x = count t i y

namespace Model

variable {D : ℕ} {Trace : Type*} (M : Model D Trace)

/-- Common support at positive exponents, plus the same-SCC unit bound,
suffices for the model's invariant-local-count hypothesis. -/
def ofSupportAndUnit
    (cap : Trace → ℕ) (count : Trace → Fin D → ℕ → ℕ)
    (cross : Trace → Finset (Fin D)) (support : Trace → Fin D → Prop)
    (hSupport : ∀ (t : Trace) (i : Fin D) (x : ℕ), 0 < x →
      (0 < count t i x ↔ support t i))
    (hUnit : ∀ (t : Trace) (i : Fin D), i ∉ cross t →
      ∀ x : ℕ, 0 < x → count t i x ≤ 1) : Model D Trace where
  cap := cap
  count := count
  crossSet := cross
  noncrossingInvariant t i hcross x y hx hy := by
    classical
    have h1 := hUnit t i hcross x hx
    have h2 := hUnit t i hcross y hy
    by_cases hs : support t i
    · have h3 := (hSupport t i x hx).mpr hs
      have h4 := (hSupport t i y hy).mpr hs
      omega
    · have h3 : ¬0 < count t i x := fun h => hs ((hSupport t i x hx).mp h)
      have h4 : ¬0 < count t i y := fun h => hs ((hSupport t i y hy).mp h)
      omega


def weight (t : Trace) (x : Fin D → ℕ) : ℕ :=
  M.cap t * ∏ i, M.count t i (x i)


/-- Positivity of a weighted trace is transported by coordinatewise
support invariance, even for crossing coordinates. -/
theorem weight_pos_iff (t : Trace) (x y : Fin D → ℕ)
    (hSupport : ∀ i, (0 < M.count t i (x i)) ↔ (0 < M.count t i (y i))) :
    (0 < M.weight t x) ↔ (0 < M.weight t y) := by
  simp only [Nat.pos_iff_ne_zero, weight, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies] at *
  exact and_congr_right fun _ => forall_congr' hSupport

def restrictExponents (S : Finset (Fin D)) (high low : Fin D → ℕ) : Fin D → ℕ :=
  fun i => if i ∈ S then high i else low i

/-- Changing off-class positive exponents leaves a trace weight unchanged. -/
theorem weight_eq_of_agree (t : Trace) (x y : Fin D → ℕ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (h : ∀ i ∈ M.crossSet t, x i = y i) :
    M.weight t x = M.weight t y := by
  unfold weight
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ M.crossSet t
  · rw [h i hi]
  · exact M.noncrossingInvariant t i hi (x i) (y i) (hx i) (hy i)

section Finite

variable [Fintype Trace]

def score (x : Fin D → ℕ) : ℕ := ∑ t, M.weight t x

def classScore (S : Finset (Fin D)) (x : Fin D → ℕ) : ℕ :=
  ∑ t ∈ Finset.univ with M.crossSet t = S, M.weight t x

def smallSets (D d : ℕ) : Finset (Finset (Fin D)) :=
  (Finset.univ.powerset).filter (fun S : Finset (Fin D) => S.card < d)

@[simp] theorem mem_smallSets (S : Finset (Fin D)) (d : ℕ) :
    S ∈ smallSets D d ↔ S.card < d := by
  simp [smallSets]

/-- Raising exactly the coordinates in a crossing class captures the
all-high contribution of that class, without requiring any monotonicity. -/
theorem classScore_eq_restrict (S : Finset (Fin D)) (high low : Fin D → ℕ)
    (hh : ∀ i, 0 < high i) (hl : ∀ i, 0 < low i) :
    M.classScore S high = M.classScore S (restrictExponents S high low) := by
  unfold classScore
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : M.crossSet t = S := (Finset.mem_filter.mp ht).2
  apply M.weight_eq_of_agree t _ _ hh
  · intro i
    by_cases hi : i ∈ S <;> simp [restrictExponents, hi, hh i, hl i]
  · intro i hi
    rw [ht'] at hi
    simp [restrictExponents, hi]

theorem classScore_le_score (S : Finset (Fin D)) (x : Fin D → ℕ) :
    M.classScore S x ≤ M.score x := by
  unfold classScore score
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset _ _
  · intro t _ _
    exact Nat.zero_le _

/-- Hypothesis `hzero` is precisely the absence of nonzero high-profile
traces with at least `d` crossings. -/
theorem score_eq_small_classes (d : ℕ) (high : Fin D → ℕ)
    (hzero : ∀ t, d ≤ (M.crossSet t).card → M.weight t high = 0) :
    M.score high = ∑ S ∈ smallSets D d, M.classScore S high := by
  classical
  have h := Finset.sum_fiberwise_eq_sum_filter Finset.univ (smallSets D d)
    M.crossSet (fun t => M.weight t high)
  unfold classScore score
  rw [h, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : M.crossSet t ∈ smallSets D d
  · simp [ht]
  · have hc : d ≤ (M.crossSet t).card := Nat.le_of_not_gt (by
      simpa only [mem_smallSets] using ht)
    simp [ht, hzero t hc]

/-- Core witness-sum inequality of the half-degree argument. -/
theorem score_le_sum_witnesses (d : ℕ) (high low : Fin D → ℕ)
    (hh : ∀ i, 0 < high i) (hl : ∀ i, 0 < low i)
    (hzero : ∀ t, d ≤ (M.crossSet t).card → M.weight t high = 0) :
    M.score high ≤
      ∑ S ∈ smallSets D d, M.score (restrictExponents S high low) := by
  rw [M.score_eq_small_classes d high hzero]
  apply Finset.sum_le_sum
  intro S _
  rw [M.classScore_eq_restrict S high low hh hl]
  exact M.classScore_le_score S _

theorem score_le_num_classes_mul_budget (d : ℕ) (high low : Fin D → ℕ)
    (hh : ∀ i, 0 < high i) (hl : ∀ i, 0 < low i)
    (hzero : ∀ t, d ≤ (M.crossSet t).card → M.weight t high = 0)
    (budget : ℕ)
    (hbudget : ∀ S ∈ smallSets D d, M.score (restrictExponents S high low) ≤ budget) :
    M.score high ≤ (smallSets D d).card * budget :=
  (M.score_le_sum_witnesses d high low hh hl hzero).trans (by
    simpa using Finset.sum_le_sum hbudget)

end Finite

theorem card_smallSets (D d : ℕ) :
    (smallSets D d).card = ∑ k ∈ Finset.range d, D.choose k := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := Finset.card) (s := smallSets D d) (t := Finset.range d) (by
      intro S hS
      exact Finset.mem_range.mpr ((mem_smallSets S d).mp hS))]
  apply Finset.sum_congr rfl
  intro k hk
  have h : (smallSets D d).filter (fun S => S.card = k) =
      (Finset.univ : Finset (Fin D)).powersetCard k := by
    ext S
    simp only [Finset.mem_filter, mem_smallSets, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · exact fun hh => hh.2
    · intro hS
      exact ⟨hS ▸ Finset.mem_range.mp hk, hS⟩
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem card_smallSets_le (D d : ℕ) :
    (smallSets D d).card ≤ d * (D + 1) ^ (d - 1) := by
  rw [card_smallSets]
  have h : ∀ k ∈ Finset.range d, D.choose k ≤ (D + 1) ^ (d - 1) := by
    intro k hk
    exact (Nat.choose_le_pow D k).trans
      ((Nat.pow_le_pow_left (Nat.le_succ D) k).trans
        (Nat.pow_le_pow_right (Nat.succ_pos D) (by
          have := Finset.mem_range.mp hk
          omega)))
  simpa using Finset.sum_le_sum h


/-- In the concrete sparse witness profile, the total variable length
scales with the number of high coordinates, not with the full all-high length. -/
theorem sum_restrict_high_one (S : Finset (Fin D)) :
    ∑ i, restrictExponents S (fun _ => D + 1) (fun _ => 1) i =
      D + S.card * D := by
  calc
    _ = ∑ i : Fin D, (1 + if i ∈ S then D else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [restrictExponents, hi, Nat.add_comm]
    _ = D + S.card * D := by
      classical
      simp [Finset.sum_add_distrib]

theorem sum_restrict_high_one_le (S : Finset (Fin D)) (d : ℕ)
    (hS : S ∈ smallSets D d) :
    ∑ i, restrictExponents S (fun _ => D + 1) (fun _ => 1) i ≤ d * D := by
  rw [sum_restrict_high_one, Nat.add_comm D, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right D (Nat.succ_le_of_lt ((mem_smallSets S d).mp hS))

/-- If a sparse-high test has the uniform global degree budget, the total
all-high trace count has the combinatorial (D^{2d-1}) ceiling. -/
theorem score_le_degree_budget [Fintype Trace] (d : ℕ) (hd : 0 < d)
    (high low : Fin D → ℕ) (hh : ∀ i, 0 < high i) (hl : ∀ i, 0 < low i)
    (hzero : ∀ t, d ≤ (M.crossSet t).card → M.weight t high = 0)
    (C : ℕ)
    (hbudget : ∀ S ∈ smallSets D d,
      M.score (restrictExponents S high low) ≤ C * (D + 1) ^ d) :
    M.score high ≤ C * d * (D + 1) ^ (2 * d - 1) := by
  refine (M.score_le_num_classes_mul_budget d high low hh hl hzero _ hbudget).trans ?_
  calc
    (smallSets D d).card * (C * (D + 1) ^ d) ≤
        (d * (D + 1) ^ (d - 1)) * (C * (D + 1) ^ d) :=
          Nat.mul_le_mul_right _ (card_smallSets_le D d)
    _ = C * d * (D + 1) ^ (2 * d - 1) := by
        rw [show 2 * d - 1 = (d - 1) + d by omega, pow_add]
        ac_rfl

#print axioms ofSupportAndUnit
#print axioms weight_pos_iff
#print axioms sum_restrict_high_one_le
#print axioms weight_eq_of_agree
#print axioms classScore_eq_restrict
#print axioms score_eq_small_classes
#print axioms score_le_sum_witnesses
#print axioms card_smallSets
#print axioms score_le_degree_budget

end Model
end SccTraceBudget
