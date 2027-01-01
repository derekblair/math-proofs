import MathProofs.DyadicRank.BitmapCapacity

/-! Sharpness for unrestricted placements of equal positive lengths.
This argument does not require that the displayed layout be reachable
from an empty bank by first fit. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap

def wall (L i : ℕ) := i*(L+(L-1)) + (L-1)

private theorem wall_end (L i : ℕ) : wall L i + L = (i+1)*(L+(L-1)) := by
  rw [wall,Nat.succ_mul]
  omega

private theorem hits_wall {L b : ℕ} (h : 0 < L) (r : ℕ) (hb : b < r*(L+(L-1))) :
    ∃ i < r, ∃ j, b ≤ j ∧ j < b+L ∧ wall L i ≤ j ∧ j < wall L i+L := by
  induction r with
  | zero => rw [zero_mul] at hb; omega
  | succ r ih =>
    by_cases e : b < r*(L+(L-1))
    · obtain ⟨i,hi,hj⟩ := ih e
      exact ⟨i,by omega,hj⟩
    rw [← wall_end] at hb
    have hw : wall L r < b+L := by unfold wall; omega
    exact ⟨r,by omega,max b (wall L r),le_max_left _ _,max_lt (by omega) hw,
      le_max_right _ _,max_lt hb (by omega)⟩

/-- Leave a gap of L-1 before each of r intervals. They fit even
one cell below the guarantee, where every possible start is blocked.
At the guarantee the last L cells are free. -/
theorem capacity_sharp (r L : ℕ) (h : 0 < L) :
    (∀ i j, i < j → wall L i+L ≤ wall L j) ∧
    (∀ i < r, wall L i+L ≤ capacity (r+1) L - L) ∧
    (∀ b, b+L ≤ capacity (r+1) L - 1 →
      ∃ i < r, ∃ j, b ≤ j ∧ j < b+L ∧ wall L i ≤ j ∧ j < wall L i+L) := by
  rw [capacity_succ]
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    rw [wall_end]
    exact (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hij)).trans (Nat.le_add_right _ _)
  · intro i hi
    rw [wall_end,Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
  · intro b hb
    exact hits_wall h r (by omega)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
