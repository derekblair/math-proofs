import MathProofs.DyadicRank.FlatLaunch

/-! A uniform probe bound for every command, including failures.
One directory scan pays for the prefix and the final length write. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)
open Arena (Word)
open Slab (Bank)
variable {m c w : ℕ} {a : Pool m c}

def editLimit (m c : ℕ) := 3*(m*cursorWidth c)+2*c

theorem scan_le (a : Pool m c) : a.scanCost ≤ 2*(m*cursorWidth c) := by
  have h := Nat.mul_le_mul_right (cursorWidth c) (min_le_right (a.gap+1) m)
  unfold Pool.scanCost
  omega

theorem insertCost_le (hr : a.Room w) : a.insertCost w ≤ editLimit m c := by
  have hs := scan_le a
  have hi := cell_end (cursorWidth c) hr.2.1
  have hc := hr.2.2
  unfold Pool.insertCost Pool.tailSize editLimit
  omega

theorem retireCost_le (h : a.Fits) {i : ℕ} (hi : i < m) :
    a.retireCost i ≤ editLimit m c := by
  have hs := cell_end (cursorWidth c) hi
  have hc := h.bound
  unfold Pool.retireCost Pool.tailSize editLimit
  omega

theorem insert_le (h : a.Fits) (x : Word w) : (a.insert x).2 ≤ editLimit m c := by
  rw [Compaction.insert_eq h]
  by_cases hr : a.Room w
  · rw [ite_eq_left hr]
    exact insertCost_le hr
  · rw [ite_eq_right hr]
    exact (scan_le a).trans (by unfold editLimit; omega)

theorem retire_le (h : a.Fits) (i : ℕ) : (a.retire i).2 ≤ editLimit m c := by
  rw [Compaction.retire_eq h]
  by_cases hi : i < m
  · rw [ite_eq_left hi]
    by_cases hz : a.len i = 0
    · rw [ite_eq_left hz]
      have hs := cell_end (cursorWidth c) hi
      change cursorWidth c ≤ _
      unfold editLimit
      omega
    · rw [ite_eq_right hz]
      exact retireCost_le h hi
  · rw [ite_eq_right hi]
    exact Nat.zero_le _

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
