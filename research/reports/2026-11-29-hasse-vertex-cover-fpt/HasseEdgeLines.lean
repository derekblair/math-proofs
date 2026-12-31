import HasseEdgeAffineBits
import HasseEdgeVisitSums

/-! Recognize affine visits by an exact equality at the encoding base.
The intercept is the magnitude at t = 2. On the negative branch we
count the complement of the predecessor throughout the progression. -/
namespace HasseCounting.Stack.Minor.Affine
open Residue
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 400

def length : ℕ := 60555267

private def line (a b : ℕ) : ℤ := (a : ℤ) * ((base : ℤ)-2) + b
private def slope (x : ℤ) := (recover 3 x - recover 2 x).natAbs
private def start (x : ℤ) := (recover 2 x).natAbs

/-- The size test skips large codes. The equality validates both the
suggested coefficients and the orientation, even for constant visits. -/
def selected (x : ℤ) : Bool :=
  decide (x.natAbs < 2^355) &&
    decide (0 < start x ∧ slope x * length + start x < 2^52 ∧
      x = if x < 0 then -line (slope x) (start x) else line (slope x) (start x))

def charge (x : ℤ) :=
  if selected x then
    if x < 0 then length*321 - bitSum length (slope x) (start x - 1)
    else bitSum length (slope x) (start x)
  else 0

def remaining (i : ℕ) (x : ℤ) :=
  if selected x then 0 else fastInspection 320 (recover (i+2) x)

private theorem centered {i : ℕ} (hi : i < length) {x y : ℤ}
    (eq : Int.ModEq ((base : ℤ) - ((i+2 : ℕ) : ℤ)) x y)
    (lo : -(2:ℤ)^52 ≤ y) (lt : y < 2^52) : recover (i+2) x = y := by
  have h : (x + 2^320) % ((base : ℤ) - ((i+2 : ℕ) : ℤ)) =
      (y + 2^320) % ((base : ℤ) - ((i+2 : ℕ) : ℤ)) :=
    eq.add (show Int.ModEq ((base : ℤ) - ((i+2 : ℕ) : ℤ)) (2^320) (2^320) by rfl)
  have left : (2:ℤ)^52 ≤ 2^320 := by decide
  have right : (2:ℤ)^52 + 2^320 + ((length+2 : ℕ) : ℤ) < (base : ℤ) := by decide
  have lower : 0 ≤ y + (2:ℤ)^320 := by omega
  have upper : y + (2:ℤ)^320 < (base : ℤ) - ((i+2 : ℕ) : ℤ) := by omega
  rw [recover, h, Int.emod_eq_of_lt lower upper]
  omega

private theorem line_at (a b i : ℕ) :
    Int.ModEq ((base : ℤ) - ((i+2 : ℕ) : ℤ)) (line a b) ((a*i+b : ℕ) : ℤ) := by
  let m := (base : ℤ) - ((i+2 : ℕ) : ℤ)
  have zero : Int.ModEq m m 0 := by simp [Int.ModEq]
  have eq : line a b = ((a*i+b : ℕ) : ℤ) + (a : ℤ)*m := by
    unfold line m
    push_cast
    ring
  rw [eq]
  have times := (show Int.ModEq m (a : ℤ) a by rfl).mul zero
  have h := (show Int.ModEq m ((a*i+b : ℕ) : ℤ) ((a*i+b : ℕ) : ℤ) by rfl).add times
  simpa only [mul_zero, add_zero] using h

private theorem line_price {a b : ℕ} (pos : 0 < b) (fit : a*length+b < 2^52)
    (x : ℤ) (eq : x = if x < 0 then -line a b else line a b) :
    (∑ i ∈ Finset.range length, fastInspection 320 (recover (i+2) x)) =
      if x < 0 then length*321 - bitSum length a (b-1) else bitSum length a b := by
  have range (i : ℕ) (hi : i ∈ Finset.range length) :
      0 < ((a*i+b : ℕ) : ℤ) ∧ ((a*i+b : ℕ) : ℤ) < 2^52 := by
    have upper := lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul_left a (Finset.mem_range.mp hi).le) b) fit
    exact ⟨by omega, by exact_mod_cast upper⟩
  by_cases neg : x < 0
  · rw [ite_eq_left neg] at eq ⊢
    rw [negative_sum (show a*length+(b-1) < 2^52 by omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨p,u⟩ := range i hi
    have v := centered (Finset.mem_range.mp hi) (line_at a b i).neg (by omega) (by omega)
    rw [eq, v, fastInspection_eq, compactInspection, ite_eq_right (by omega :
      -((a*i+b : ℕ) : ℤ) ≠ 0), ite_eq_left (by omega : -((a*i+b : ℕ) : ℤ) < 0),
      Int.natAbs_neg, Int.natAbs_natCast, predecessor_bits _ (by omega : 0 < a*i+b),
      show a*i+b-1 = a*i+(b-1) by omega]
    omega
  · rw [ite_eq_right neg] at eq ⊢
    rw [bitSum_eq fit]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨p,u⟩ := range i hi
    have v := centered (Finset.mem_range.mp hi) (line_at a b i) (by omega) u
    rw [eq, v, fastInspection_eq, compactInspection, ite_eq_right p.ne',
      ite_eq_right (not_lt.mpr p.le), Int.natAbs_natCast]

theorem split_cost (x : ℤ) :
    (∑ i ∈ Finset.range length, fastInspection 320 (recover (i+2) x)) =
      charge x + ∑ i ∈ Finset.range length, remaining i x := by
  by_cases h : selected x = true
  · have valid := h
    simp only [selected, Bool.and_eq_true, decide_eq_true_eq] at valid
    have ok := valid.2
    simp only [remaining, charge, ite_eq_left h, Finset.sum_const_zero, Nat.add_zero]
    exact line_price ok.1 ok.2.1 x ok.2.2
  simp only [remaining, charge, ite_eq_right h, Nat.zero_add]

end HasseCounting.Stack.Minor.Affine
