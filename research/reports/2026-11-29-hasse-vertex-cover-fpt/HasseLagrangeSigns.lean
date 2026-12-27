import HasseLagrangeFormula

/-! Determine both sign passes from the record count. The sample
numerators may have either sign and the points need not be sorted.
Only distinctness, unit common denominator and a positive result matter. -/
namespace HasseCounting.Stack.Lagrange

/-- Appending a node changes the old weights as well as contributing
one new term. The two products differ by a sign in every factor. -/
theorem denominator_step (t : ℕ → ℕ) (a : ℕ → ℤ) (k : ℕ) :
    lagAccD t a 1 (k+1) (k+1) =
      lagAccD t a 1 k k * ((-1)^k * lagDen t (k+1) k ^ 2) := by
  have old (m : ℕ) (hm : m ≤ k) :
      lagAccD t a 1 (k+1) m = lagAccD t a 1 k m *
        ∏ j ∈ Finset.range m, ((t k : ℤ) - t j) := by
    induction m with
    | zero => simp [lagAccD]
    | succ m ih =>
      have ne : k ≠ m := by omega
      have fresh : k ∉ others k m := fun h => (lt_irrefl k) (mem_others.mp h).1
      have step : lagDen t (k+1) m = ((t k : ℤ) - t m) * lagDen t k m := by
        unfold lagDen
        rw [others_succ, ite_eq_right ne, Finset.prod_insert fresh]
      rw [lagAccD, lagAccD, ih (by omega), step, Finset.prod_range_succ]
      ring
  have last : others (k+1) k = Finset.range k := by
    ext j
    rw [mem_others, Finset.mem_range]
    omega
  have flip : (∏ j ∈ Finset.range k, ((t k : ℤ) - t j)) =
      (-1)^k * lagDen t (k+1) k := by
    rw [lagDen, last]
    calc
      _ = ∏ j ∈ Finset.range k, ((-1 : ℤ) * ((t j : ℤ) - t k)) := by
        exact Finset.prod_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [lagAccD, old k le_rfl, flip]
  ring

private theorem triangular_step (k : ℕ) :
    (k+1)*((k+1)-1)/2 = k*(k-1)/2 + k := by
  have grow : (k+1)*((k+1)-1) = k*(k-1) + 2*k := by
    cases k with
    | zero => rfl
    | succ k =>
      change (k+1+1)*((k+1+1)-1) = (k+1)*((k+1)-1) + 2*(k+1)
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
      ring
  rw [grow]
  omega

/-- One negative factor per unordered pair. -/
def denominatorNegative (k : ℕ) : Bool := decide (k*(k-1)/2 % 2 = 1)

theorem denominator_sign (t : ℕ → ℕ) (a : ℕ → ℤ) (k : ℕ)
    (inj : ∀ i < k, ∀ j < k, t i = t j → i = j) :
    decide (lagAccD t a 1 k k < 0) = denominatorNegative k := by
  have factor : ∃ b : ℤ, 0 < b ∧ lagAccD t a 1 k k = (-1)^(k*(k-1)/2) * b := by
    induction k with
    | zero => exact ⟨1, by decide, by simp [lagAccD]⟩
    | succ k ih =>
      obtain ⟨b, pos, eq⟩ := ih (fun i hi j hj h => inj i (by omega) j (by omega) h)
      have nz := lagDen_ne_zero inj (Nat.lt_succ_self k)
      refine ⟨b * lagDen t (k+1) k ^ 2, mul_pos pos (sq_pos_of_ne_zero nz), ?_⟩
      rw [denominator_step, eq, triangular_step, pow_add]
      ring
  obtain ⟨b, pos, eq⟩ := factor
  have reduce (n : ℕ) : (-1 : ℤ)^n = (-1 : ℤ)^(n%2) := by
    calc
      _ = (-1 : ℤ)^(n%2 + 2*(n/2)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul]; norm_num
  rw [eq, reduce]
  unfold denominatorNegative
  rcases show k*(k-1)/2 % 2 = 0 ∨ k*(k-1)/2 % 2 = 1 by omega with h | h
  · simp [h, not_lt.mpr pos.le]
  · simp [h, pos]

/-- For a positive result there are either two negative operands or
none. The resulting clock needs just the three table dimensions. -/
def positiveTicks (k W w : ℕ) : ℕ :=
  closedTicks k W w (denominatorNegative k) (denominatorNegative k)

theorem positiveTicks_exact (t : ℕ → ℕ) (a : ℕ → ℤ) (k W w : ℕ)
    (inj : ∀ i < k, ∀ j < k, t i = t j → i = j)
    (hp : 1 ≤ W) (hw : w ≤ W) {v : ℤ} (pos : 0 < v)
    (value : lagrange t a 1 k = (v : ℚ)) :
    lagrangeTicks k W w (decide (lagAccN t a 1 k k < 0)) (decide (lagAccD t a 1 k k < 0)) =
      positiveTicks k W w := by
  obtain ⟨ratio, nz⟩ := lagAcc_value t a (one_ne_zero : (1 : ℤ) ≠ 0) k
    (fun _ hi => lagDen_ne_zero inj hi) k le_rfl
  have num : lagAccN t a 1 k k = v * lagAccD t a 1 k k := by
    have e := (div_eq_iff (show (lagAccD t a 1 k k : ℚ) ≠ 0 by exact_mod_cast nz)).mp
      (ratio.trans value)
    exact_mod_cast e
  have same : decide (lagAccN t a 1 k k < 0) = decide (lagAccD t a 1 k k < 0) := by
    rw [num]
    apply decide_eq_decide.mpr
    constructor
    · intro neg
      by_contra! nonneg
      exact (not_lt.mpr (mul_nonneg pos.le nonneg)) neg
    · exact mul_neg_of_pos_of_neg pos
  unfold positiveTicks
  rw [same, denominator_sign t a k inj, lagrangeTicks_closed _ _ _ _ _ hp hw]

end HasseCounting.Stack.Lagrange
