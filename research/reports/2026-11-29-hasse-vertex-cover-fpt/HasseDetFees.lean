import HasseDetPositions

/-! The digit square at order m+1 adds the two orientations of each
pair containing m and one diagonal entry. The sign scan omits the
diagonal. This gives cubic sums without iterating over the square. -/
namespace HasseCounting.Stack.Det

def offFee (f : ℕ → ℕ → ℕ) (x y : ℕ) := if x = y then 0 else f x y

private theorem square_step (m : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+1), f i j) =
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, f i j) + f m m +
      ∑ i ∈ Finset.range m, (f m i + f i m) := by
  simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
  omega

private theorem choose_step (m : ℕ) :
    (m+1).choose 2 = m.choose 2 + m ∧ (m+1).choose 3 = m.choose 3 + m.choose 2 := by
  constructor
  · change (m+1).choose (1+1) = _
    rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_comm]
  · change (m+1).choose (2+1) = _
    rw [Nat.choose_succ_succ', Nat.add_comm]

private theorem square_eq (m : ℕ) : m*m = 2*m.choose 2 + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [(choose_step m).1, Nat.succ_mul, Nat.mul_succ, ih]
    omega

/-- Avoid recursive reduction of a large binomial coefficient in
each arithmetic specialization of the clock. -/
theorem order168_counts : Nat.choose 168 2 = 14028 ∧ Nat.choose 168 3 = 776216 := by
  have triples (m : ℕ) : 3*m.choose 3 + 2*m.choose 2 = m*m.choose 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [(choose_step m).1, (choose_step m).2]
      have sq := square_eq m
      nlinarith
  have two := square_eq 168
  have three := triples 168
  omega

theorem digit_total (m : ℕ) :
    (∑ i ∈ Finset.range m, digitFee i) = 7*m.choose 2 + 14*m := by
  simp only [digitFee, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.mul_sum, sum_indices]
  ring

theorem filter_total (m : ℕ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, filterFee i j) =
      27*m.choose 3 + 53*m.choose 2 + 20*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (∑ i ∈ Finset.range m, (filterFee m i + filterFee i m)) =
        ∑ i ∈ Finset.range m, (13*i + (7*m+36)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have lt := Finset.mem_range.mp hi
      simp only [filterFee, ite_eq_right lt.ne, ite_eq_right lt.ne', min_eq_left lt.le, min_eq_right lt.le]
      ring
    have diag : filterFee m m = 10*m+20 := by simp [filterFee]; omega
    rw [square_step, ih, diag, h, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_indices, Finset.sum_const, Finset.card_range, smul_eq_mul,
      (choose_step m).1, (choose_step m).2]
    have hh := square_eq m
    nlinarith

theorem sign_total (m W : ℕ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, offFee (signFee W) i j) =
      33*m.choose 3 + (63+6*W)*m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (∑ i ∈ Finset.range m, (offFee (signFee W) m i + offFee (signFee W) i m)) =
        ∑ i ∈ Finset.range m, (19*i + (7*m+56+6*W)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have lt := Finset.mem_range.mp hi
      simp only [offFee, signFee, ite_eq_right lt.ne, ite_eq_right lt.ne', ite_eq_left lt,
        ite_eq_right (not_lt_of_ge lt.le), min_eq_left lt.le, min_eq_right lt.le]
      ring
    have diag : offFee (signFee W) m m = 0 := by simp [offFee]
    rw [square_step, ih, diag, h, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_indices, Finset.sum_const, Finset.card_range, smul_eq_mul,
      (choose_step m).1, (choose_step m).2]
    have hh := square_eq m
    nlinarith

end HasseCounting.Stack.Det
