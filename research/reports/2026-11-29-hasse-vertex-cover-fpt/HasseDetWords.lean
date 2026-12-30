import HasseDetPositions

/-! Sum the costs paid on all base-b tuples, including the final wrap.
Splitting off the lowest digit lets us count fixed positions without
materializing a list of tuples. -/
namespace HasseCounting.Stack.Det
open Odometer

theorem sum_blocks (b k : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range (k*b), f i) =
      ∑ q ∈ Finset.range k, ∑ d ∈ Finset.range b, f (d+b*q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    apply congrArg (fun x => (∑ q ∈ Finset.range k, ∑ d ∈ Finset.range b, f (d+b*q)) + x)
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Nat.mul_comm k b, Nat.add_comm (b*k)]

private theorem words_cons {b : ℕ} (hb : 0 < b) (n : ℕ) (F : List ℕ → ℕ) :
    (∑ i ∈ Finset.range (b^(n+1)), F (unrank b (n+1) i)) =
      ∑ q ∈ Finset.range (b^n), ∑ d ∈ Finset.range b, F (d :: unrank b n q) := by
  rw [pow_succ, sum_blocks]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun d hd => ?_
  have lt := Finset.mem_range.mp hd
  rw [unrank, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt,
    Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt lt, Nat.zero_add]

private theorem fixed_digit {b n i : ℕ} (hb : 0 < b) (hi : i < n) (g : ℕ → ℕ) :
    (∑ r ∈ Finset.range (b^n), g ((unrank b n r).getD i 0)) =
      b^(n-1) * ∑ x ∈ Finset.range b, g x := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [words_cons hb n (fun w => g (w.getD i 0))]
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, Finset.sum_const, Finset.card_range,
        smul_eq_mul, Nat.add_sub_cancel]
    | succ i =>
      simp only [List.getD_cons_succ, Finset.sum_const, Finset.card_range, smul_eq_mul]
      rw [← Finset.mul_sum, ih (i := i) (by omega), ← Nat.mul_assoc, ← pow_succ',
        show n-1+1 = n+1-1 by omega]

private theorem fixed_pair {b n i j : ℕ} (hb : 0 < b) (hi : i < n) (hj : j < i)
    (f : ℕ → ℕ → ℕ) :
    (∑ r ∈ Finset.range (b^n), f ((unrank b n r).getD i 0) ((unrank b n r).getD j 0)) =
      b^(n-2) * ∑ x ∈ Finset.range b, ∑ y ∈ Finset.range b, f x y := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    rw [words_cons hb n (fun w => f (w.getD i 0) (w.getD j 0))]
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getD_cons_succ, List.getD_cons_zero, show n+1-2 = n-1 by omega]
        exact fixed_digit hb (show i < n by omega) (fun x => ∑ y ∈ Finset.range b, f x y)
      | succ j =>
        simp only [List.getD_cons_succ, Finset.sum_const, Finset.card_range, smul_eq_mul]
        rw [← Finset.mul_sum, ih (i := i) (j := j) (by omega) (by omega),
          ← Nat.mul_assoc, ← pow_succ', show n-2+1 = n+1-2 by omega]

theorem words_singles {m : ℕ} (hm : 0 < m) (g : ℕ → ℕ) :
    (∑ r ∈ Finset.range (m^m), singles m g (unrank m m r)) =
      m^m * ∑ x ∈ Finset.range m, g x := by
  unfold singles
  rw [Finset.sum_comm]
  have col (i : Fin m) := fixed_digit hm i.isLt g
  simp only [col, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Nat.mul_assoc, ← pow_succ', show m-1+1 = m by omega]

theorem words_doubles {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ → ℕ) :
    (∑ r ∈ Finset.range (m^m), doubles m f (unrank m m r)) =
      m.choose 2 * m^(m-2) * ∑ x ∈ Finset.range m, ∑ y ∈ Finset.range m, f x y := by
  unfold doubles
  rw [Finset.sum_comm, Nat.mul_assoc, ← doubles_const]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have lt : j < i := Finset.mem_Iio.mp hj
  exact fixed_pair hm i.isLt (show j.val < i.val from lt) f

/- A zero digit adds one refill and propagates the borrow. The extra
flag push is charged once, at the empty tail of the all-zero tuple. -/
private def extra (b : ℕ) (w : List ℕ) := decrementTicks b w - 3

private theorem extra_sum {b : ℕ} (hb : 0 < b) (n : ℕ) :
    (∑ r ∈ Finset.range (b^n), extra b (unrank b n r)) =
      (2*b+4) * (∑ i ∈ Finset.range n, b^i) + 1 := by
  induction n with
  | zero => simp [extra, decrementTicks, unrank, borrows, wraps]
  | succ n ih =>
    have step (w : List ℕ) (d : ℕ) :
        extra b (d :: w) = if d = 0 then extra b w + (2*b+4) else 0 := by
      cases d with
      | zero =>
        rw [ite_eq_left rfl]
        simp only [extra, decrementTicks, borrows, wraps, Nat.add_mul, Nat.one_mul]
        by_cases h : wraps w = true <;> simp [h] <;> omega
      | succ d => simp [extra, decrementTicks, borrows, wraps]
    have head (w : List ℕ) : (∑ d ∈ Finset.range b, extra b (d :: w)) =
        extra b w + (2*b+4) := by simp [step, hb]
    rw [words_cons hb n (extra b)]
    simp only [head, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range,
      smul_eq_mul, Finset.sum_range_succ]
    ring

theorem words_decrement {m : ℕ} (hm : 0 < m) :
    (∑ i ∈ Finset.range (m^m), decrementTicks m (unrank m m i)) =
      3*m^m + (2*m+4)*(∑ i ∈ Finset.range m, m^i) + 1 := by
  have eq (w : List ℕ) : decrementTicks m w = 3 + extra m w := by
    unfold extra decrementTicks
    split <;> omega
  simp only [eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    extra_sum hm]
  ring

/-- The odometer visits ranks in reverse. Separate the payload from
the decrement, one loop step per tuple and the final exit. -/
theorem sweep_forward (b n : ℕ) (cost : List ℕ → ℕ) :
    sweepTicks b n cost =
      (∑ i ∈ Finset.range (b^n), cost (unrank b n i)) +
      (∑ i ∈ Finset.range (b^n), decrementTicks b (unrank b n i)) + b^n + 1 := by
  unfold sweepTicks
  rw [Finset.sum_range_reflect (fun i =>
    cost (unrank b n i) + decrementTicks b (unrank b n i) + 1) (b^n)]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Nat.mul_one]

end HasseCounting.Stack.Det
