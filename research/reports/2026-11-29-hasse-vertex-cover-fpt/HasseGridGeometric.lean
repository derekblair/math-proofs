import HasseGridPacking

/-! Initialize a block by summation by parts. Each step takes two
endpoint values and lowers the degree. No loop over the fields of the
block is needed. Intermediate sums and the division are signed. -/
namespace HasseCounting.Stack.Minor.Packing
open Differences
set_option maxHeartbeats 1400000

private theorem telescope (q : ℤ) (f : ℕ → ℤ) (B : ℕ) :
    q^B * f B - f 0 - q * (∑ i ∈ Finset.range B, q^i * (f (i+1) - f i)) =
      (∑ i ∈ Finset.range B, q^i * f i) * (q-1) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
    linear_combination ih

/-- The third argument is the order of the first vanishing difference.
The shift supplies the full positional weight of the upper endpoint. -/
def geometric (w B : ℕ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | k+1, f =>
    let q := (2 : ℤ)^w
    let top : ℤ := ((1 : ℕ) <<< (w*B) : ℕ)
    (top * f B - f 0 - q * geometric w B k (fun i => f (i+1) - f i)) / (q-1)

theorem geometric_eq (w B k : ℕ) (f : ℕ → ℤ) (hw : 0 < w)
    (stop : ∀ i, difference k f i = 0) :
    geometric w B k f = ∑ i ∈ Finset.range B, (2 : ℤ)^(w*i) * f i := by
  induction k generalizing f with
  | zero =>
    have zero : ∀ i, f i = 0 := stop
    simp [geometric, zero]
  | succ k ih =>
    have ne : (2 : ℤ)^w - 1 ≠ 0 :=
      sub_ne_zero.mpr (one_lt_pow₀ (by decide : (1 : ℤ) < 2) hw.ne').ne'
    have top : (((1 : ℕ) <<< (w*B) : ℕ) : ℤ) = ((2 : ℤ)^w)^B := by
      rw [Nat.shiftLeft_eq, one_mul, ← pow_mul]
      push_cast
      rfl
    rw [geometric, ih (fun i => f (i+1) - f i) stop, top]
    simp only [pow_mul]
    rw [telescope, Int.mul_ediv_cancel _ ne]

theorem geometric_poly (d : ℕ) (p : ℕ → ℤ) (w B : ℕ) (x : ℤ) (hw : 0 < w) :
    geometric w B (d+1) (fun i => poly d p (x+i)) = expanded d p w B x := by
  rw [expanded_eq]
  apply geometric_eq _ _ _ _ hw
  intro a
  simpa only [one_mul] using poly_vanish d p x 1 (d+1) (by omega) a

end HasseCounting.Stack.Minor.Packing
