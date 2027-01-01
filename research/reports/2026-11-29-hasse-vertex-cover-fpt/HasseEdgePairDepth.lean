import HasseEdgeValuations

/-! A clipped valuation suffices for all pairs of short determinants.
At zero it contributes 318, leaving the two zero charges of two steps
each. Thus the cost identity is independent of the sign and needs no
nonvanishing hypothesis. -/
namespace HasseCounting.Stack.Minor.Dyadic
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 320

private theorem depth_zero (k : ℕ) : depth k 0 = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [depth, ih, Nat.add_comm]

private theorem depth_nat (k x : ℕ) (pos : 0 < x) (fit : x < 2^k) :
    depth k (x : ℤ) = valuation x := by
  induction k generalizing x with
  | zero => rw [pow_zero] at fit; omega
  | succ k ih =>
    rw [pow_succ] at fit
    let y := x/2
    have parity : x = 2*y ∨ x = 1+2*y := by omega
    rcases parity with eq|eq
    · have hy : 0 < y := by omega
      have v : valuation (2*y) = valuation y + 1 := by
        simpa only [pow_one] using valuation_scale hy 1
      rw [eq, v, Nat.cast_mul, Nat.cast_ofNat, depth_double, ih y hy (by omega), Nat.add_comm]
    · have v : valuation (1+2*y) = 0 := by simpa using valuation_factor 0 y
      have odd : (x : ℤ) % 2 ≠ 0 := by omega
      rw [depth, ite_eq_right odd, eq, v]

private theorem positive_pair (x : ℕ) (fit : x < 2^318) :
    fastInspection 320 x + fastInspection 320 (-(x : ℤ)) + depth 318 x = 322 := by
  by_cases zero : x = 0
  · rw [zero, Nat.cast_zero, neg_zero, depth_zero]
    rfl
  have pos : 0 < x := by omega
  have small : (x : ℤ) < 2^320 := by
    exact_mod_cast fit.trans (by decide : (2:ℕ)^318 < 2^320)
  have same (z : ℤ) (lo : -(2:ℤ)^320 ≤ z) (hi : z < 2^320) :
      fastInspection 320 z = inspection 320 z :=
    (fastInspection_eq _ _).trans (inspection_compact lo hi).symm
  rw [same _ (by omega) small, same (-(x : ℤ)) (by omega) (by omega),
    depth_nat 318 x pos fit]
  exact inspection_pair pos (by exact_mod_cast small.le)

theorem pair_depth (z : ℤ) (fit : |z| < 2^318) :
    fastInspection 320 z + fastInspection 320 (-z) + depth 318 z = 322 := by
  have small : z.natAbs < 2^318 := by
    rw [← Int.natCast_natAbs] at fit
    exact_mod_cast fit
  have pair := positive_pair _ small
  have signs : z = (z.natAbs : ℤ) ∨ z = -(z.natAbs : ℤ) := by omega
  rcases signs with eq|eq
  · rw [eq]
    exact pair
  · rw [eq, neg_neg, depth_neg, Nat.add_comm (fastInspection _ _)]
    exact pair

end HasseCounting.Stack.Minor.Dyadic
