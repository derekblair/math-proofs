import HasseSweepTime

/-! The leading term of record handling is independent of which
points failed the grid tests. The mask can delete at most a bounded
number of the consecutive positive integers. -/
namespace HasseCounting.Stack.Reader

/-- The smallest possible sum of `a` distinct retained points is
1 + ... + a. The full grid gives the opposite bound. -/
theorem kept_sum_bounds (test : ℕ → Bool) (G : ℕ) :
    (kept test G).length * ((kept test G).length + 1) ≤ 2 * (kept test G).sum ∧
      2 * (kept test G).sum ≤ G * (G+1) := by
  induction G with
  | zero => simp
  | succ G ih =>
    have len := kept_length_le test G
    obtain ⟨lo, hi⟩ := ih
    simp only [kept_succ, List.sum_append, List.length_append]
    by_cases ok : test G <;> simp [ok] <;> constructor <;> nlinarith

end HasseCounting.Stack.Reader

namespace HasseCounting.Stack.SampleSweep
set_option maxHeartbeats 2000000

/-- Here u is the cube of the width scale and c bounds G+1−(n+1). -/
def sweepError (u c : ℕ) :=
  (36*u+8)*(1+c)^2 + (88*u+26)*(1+c) + 24*u + 7

theorem sweepCharge_bounds (n u c G a S : ℕ)
    (lower : n+1 ≤ a) (upper : a ≤ G) (grid : G+1 ≤ n+1+c)
    (small : a*(a+1) ≤ 2*S) (large : 2*S ≤ G*(G+1)) :
    36*u*(n+1)^5 ≤ sweepCharge G (8*u*(n+1)^3) a S ∧
    sweepCharge G (8*u*(n+1)^3) a S ≤ 36*u*(n+1)^5 + sweepError u c * (n+1)^4 := by
  let W := 8*u*(n+1)^3
  have lo : (n+1)^2 ≤ 2*S := by
    rw [pow_two]
    exact (Nat.mul_le_mul lower (lower.trans (Nat.le_succ a))).trans small
  have hi : 2*S ≤ (n+1+c)^2 := by
    rw [pow_two]
    exact large.trans (Nat.mul_le_mul ((Nat.le_succ G).trans grid) grid)
  have hg : G ≤ n+1+c := (Nat.le_succ G).trans grid
  have ha := upper.trans hg
  have low : 2*(36*u*(n+1)^5) ≤ 2*sweepCharge G W a S := by
    calc
      _ = (9*W)*(n+1)^2 := by unfold W; ring
      _ ≤ (9*W)*(2*S) := Nat.mul_le_mul_left _ lo
      _ ≤ _ := by unfold sweepCharge; poly_le'
  have high : 2*sweepCharge G W a S ≤ 2*(36*u*(n+1)^5 + sweepError u c * (n+1)^4) := by
    calc
      _ = (9*W+16)*(2*S) + 2*(11*W+23)*a + 6*G + 6*W + 14 := by
        unfold sweepCharge
        ring
      _ ≤ (9*W+16)*(n+1+c)^2 + 2*(11*W+23)*(n+1+c) + 6*(n+1+c) + 6*W + 14 := by
        gcongr
      _ ≤ _ := by unfold W sweepError; poly_le'
  exact ⟨Nat.le_of_mul_le_mul_left low (by decide), Nat.le_of_mul_le_mul_left high (by decide)⟩

end HasseCounting.Stack.SampleSweep
