import MathProofs.DyadicRank.StoredBuildBlockMove

/-! Shift only scratch registers. All local reads and writes then
lie above the live prefix of the surrounding addition tree. -/
namespace DyadicRank.StoredBuild.Block
open Tape.Formula (File slot slot_ne)
variable {I : Type} {k u s : ℕ}

def shift (k s : ℕ) : File I u → File I k
  | .inl i => .inl i
  | .inr j => slot I k (s+j.val)

theorem shift_injective (hs : s+u ≤ k) :
    Function.Injective (shift (I := I) (u := u) k s) := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      change (Sum.inl i : File I k) = Sum.inl j at h
      exact congrArg Sum.inl (Sum.inl.inj h)
    | inr j => simp [shift,slot] at h
  | inr i =>
    cases b with
    | inl j => simp [shift,slot] at h
    | inr j =>
      change slot I k (s+i.val) = slot I k (s+j.val) at h
      rcases lt_trichotomy i.val j.val with hl|he|hr
      · exact (slot_ne I (Nat.add_lt_add_left hl s) (by omega : s+j.val ≤ k) h).elim
      · exact congrArg Sum.inr (Fin.ext he)
      · exact (slot_ne I (Nat.add_lt_add_left hr s) (by omega : s+i.val ≤ k) h.symm).elim

theorem shift_first (I : Type) (u k s : ℕ) :
    shift k s (slot I u 0) = slot I k s := by
  simp only [shift,slot,Nat.zero_mod,Nat.add_zero]

theorem shift_avoids (hs : s+u ≤ k) {j : ℕ} (hj : j < s) (i : File I u) :
    slot I k j ≠ shift k s i := by
  cases i with
  | inl i => simp [slot,shift]
  | inr i => exact slot_ne I (by omega : j < s+i.val) (by omega : s+i.val ≤ k)

end DyadicRank.StoredBuild.Block
