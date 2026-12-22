import HassePointStack

/-! A width computed solely from the grid counter for an empty core. -/
namespace HasseCounting.Stack.PointEval.Two
open HasseVertexCoverFPT Ctrl

def span (n : ℕ) := n + 49
def pairBits (n : ℕ) := span n ^ 4
def budget (n : ℕ) := (n+2+(2*span n+1))*n

theorem grid_span (n : ℕ) : Layout.points 0 n = span n := by
  change n+1+48 = n+49
  omega

theorem entries_le {n t : ℕ} (ht : t ≤ span n) (i : Fin 2) :
    |entries t i| ≤ (↑(2*span n+1 : ℕ) : ℤ) := by
  fin_cases i <;> norm_num [entries, abs_le] <;> omega

def factor (n : ℕ) := (n+2)*(2*span n+1)

theorem power_le (n : ℕ) : factor n ^ n ≤ 2 ^ budget n := by
  unfold budget factor
  rw [pow_mul, pow_add]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.lt_two_pow_self).le
    (Nat.lt_two_pow_self).le) _

theorem cells_le {n t s : ℕ} (ht : t ≤ span n) (hs : s ≤ n) (i : Fin 2) :
    |nums unitMass (entries t) s i| ≤ (factor n : ℤ)^s := by
  have h := nums_bound unitMass (entries t) s _ (entries_le ht) n hs i
  simpa [factor, Fin.sum_univ_two, unitMass, Nat.add_comm n 2, add_comm (n : ℤ) 2] using h

theorem read_le {n t : ℕ} (ht : t ≤ span n) :
    |numerator (entries t) n| ≤ (↑(2 ^ budget n : ℕ) : ℤ) := by
  refine le_trans ?_ (Int.ofNat_le.mpr (power_le n))
  push_cast
  cases n with
  | zero => simp [numerator]
  | succ s =>
    rw [numerator, pow_succ']
    have h := dot_bound unitMass (entries t) (nums unitMass (entries t) s)
      _ _ (entries_le ht) (cells_le ht (Nat.le_succ s))
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    unfold factor
    push_cast
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp [unitMass]
    <;> omega

theorem factorial_le (n : ℕ) : n.factorial ≤ 2 ^ budget n := by
  refine (Nat.factorial_le_pow n).trans ((Nat.pow_le_pow_left ?_ n).trans (power_le n))
  unfold factor span
  poly_le

theorem width_le (n : ℕ) : Points.interpWidth n ≤ pairBits n := by
  unfold Points.interpWidth pairBits span
  poly_le

theorem lag_le {n k : ℕ} (hk : k ≤ span n) :
    Lagrange.lagBits k (span n) (budget n) + 2 ≤ pairBits n := by
  have h : Lagrange.lagBits k (span n) (budget n) ≤
      Lagrange.lagBits (span n) (span n) (budget n) := by
    unfold Lagrange.lagBits
    gcongr
  refine (Nat.add_le_add_right h 2).trans ?_
  unfold Lagrange.lagBits budget pairBits span
  poly_le

/-- A bound before addition, so neither dot products nor cell products
require cancellation to fit. Dropping the positive level factor also
bounds the first multiplication of each cell. -/
theorem products_le {n t s : ℕ} (ht : t ≤ span n) (hs : s < n) (i : Fin 2) :
    |dot unitMass (entries t) (nums unitMass (entries t) s)| +
      |nums unitMass (entries t) s i * entries t i * (s+1 : ℤ)| ≤
      (↑(2 ^ budget n : ℕ) : ℤ) := by
  let P := (factor n : ℤ)^s
  let Z := (↑(2 * span n + 1 : ℕ) : ℤ)
  have hx : ∀ k, |nums unitMass (entries t) s k| ≤ P := cells_le ht hs.le
  have hz : ∀ k, |entries t k| ≤ Z := entries_le ht
  have hd := dot_bound unitMass (entries t) (nums unitMass (entries t) s) Z P hz hx
  have hp : |nums unitMass (entries t) s i * entries t i * (s+1 : ℤ)| ≤ P * Z * n := by
    rw [abs_mul, abs_mul]
    have he : |(s : ℤ)+1| ≤ n := by rw [abs_of_nonneg (by positivity)]; omega
    exact mul_le_mul (mul_le_mul (hx i) (hz i) (abs_nonneg _) ((abs_nonneg _).trans (hx i)))
      he (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (hx i)) ((abs_nonneg _).trans (hz i)))
  refine (add_le_add hd hp).trans ?_
  have hf : 0 < factor n := by unfold factor; positivity
  have hl := (Nat.pow_le_pow_right hf hs).trans (power_le n)
  refine le_trans ?_ (Int.ofNat_le.mpr hl)
  rw [Nat.cast_pow, pow_succ]
  have hm : (∑ k, (unitMass k : ℤ)) = 2 := by simp [unitMass]
  rw [hm]
  change _ ≤ P * (factor n : ℤ)
  unfold Z factor
  push_cast
  apply le_of_eq
  ring

theorem budget_fits (n : ℕ) : budget n + 2 ≤ pairBits n := by
  unfold budget pairBits span
  poly_le

end HasseCounting.Stack.PointEval.Two
