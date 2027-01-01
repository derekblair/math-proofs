import MathProofs.DyadicRank.TaggedBlock
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! Bottom-up merge sort with two buffers. The run width doubles at
every pass and each pass moves every key twice. With width one, the
number of passes is at most ⌈log₂(m + 1)⌉. -/
namespace DyadicRank.StoredBit

/-- Passes with initial run width w and fuel L. -/
def passes : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | L + 1, w, m => if m ≤ w then 0 else 1 + passes L (2 * w) m

/-- Word moves of the same passes. -/
def moves : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | L + 1, w, m => if m ≤ w then 0 else 2 * m + moves L (2 * w) m

theorem passes_le (L : ℕ) : ∀ w m : ℕ, 1 ≤ w → m ≤ w * 2 ^ L → passes L w m ≤ L := by
  induction L with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ L ih =>
    intro w m hw h
    rw [Nat.pow_succ] at h
    rw [passes]
    split
    · exact Nat.zero_le _
    · have h2 : m ≤ 2 * w * 2 ^ L := by
        rw [show 2 * w * 2 ^ L = w * (2 ^ L * 2) by ring]
        exact h
      have := ih (2 * w) m (by omega) h2
      omega

theorem moves_le (L : ℕ) : ∀ w m : ℕ, 1 ≤ w → m ≤ w * 2 ^ L → moves L w m ≤ 2 * m * L := by
  induction L with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ L ih =>
    intro w m hw h
    rw [Nat.pow_succ] at h
    rw [moves, Nat.mul_succ]
    split
    · exact Nat.zero_le _
    · have h2 : m ≤ 2 * w * 2 ^ L := by
        rw [show 2 * w * 2 ^ L = w * (2 ^ L * 2) by ring]
        exact h
      have := ih (2 * w) m (by omega) h2
      omega

theorem clog_cover (m : ℕ) : m ≤ 2 ^ Nat.clog 2 (m + 1) :=
  (Nat.le_succ m).trans (Nat.le_pow_clog (by decide) (m + 1))

theorem passes_clog (m : ℕ) : passes (Nat.clog 2 (m + 1)) 1 m ≤ Nat.clog 2 (m + 1) :=
  passes_le _ 1 m (Nat.le_refl 1) (by rw [Nat.one_mul]; exact clog_cover m)

theorem moves_clog (m : ℕ) : moves (Nat.clog 2 (m + 1)) 1 m ≤ 2 * m * Nat.clog 2 (m + 1) :=
  moves_le _ 1 m (Nat.le_refl 1) (by rw [Nat.one_mul]; exact clog_cover m)

end DyadicRank.StoredBit
