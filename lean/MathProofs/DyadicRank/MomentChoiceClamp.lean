import MathProofs.DyadicRank.MomentLocalProgram

/-! Stop increasing a table entry at the measured walk count.
Repeated truncation at this same threshold preserves the comparison. -/
namespace DyadicRank.MomentChoice

theorem clip_sum (t x y : ℕ) :
    min t (min t x + min t y) = min t (x+y) := by omega

theorem clip_mul (t m x : ℕ) :
    min t (m * min t x) = min t (m*x) := by
  by_cases h : x ≤ t
  · rw [min_eq_right h]
  by_cases hz : m = 0
  · simp [hz]
  have hm : 0 < m := Nat.pos_of_ne_zero hz
  rw [min_eq_left (le_of_not_ge h),min_eq_left (Nat.le_mul_of_pos_left _ hm),
    min_eq_left ((le_of_not_ge h).trans (Nat.le_mul_of_pos_left _ hm))]

def joinRow (t m x y u v : ℕ) := min t (max (x+y) (m*(u+v)))

theorem joinRow_eq (t m x y u v : ℕ) :
    joinRow t m (min t x) (min t y) (min t u) (min t v) =
      min t (max (x+y) (m*(u+v))) := by
  have h (a b : ℕ) : min t (max a b) = max (min t a) (min t b) := by omega
  rw [joinRow,h,h,clip_sum,← clip_mul t m (min t u+min t v),clip_sum,clip_mul]

end DyadicRank.MomentChoice
