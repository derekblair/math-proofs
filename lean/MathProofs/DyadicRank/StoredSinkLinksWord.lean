import MathProofs.DyadicRank.StoredSinkLinksFamily

/-! A local shift needs no modular reduction if its enclosing file
has the two required intervals. A site passes unchanged. A scratch
register uses the carry of the full-adder chain, even at width zero. -/
noncomputable section
namespace DyadicRank.StoredSink.Links
open Tape.Formula (File)
open StoredBuild.Block (shift)
open StoredNumber (Reg)
open StoredPad (space)
open StoredPhysical (label)
variable {I : Type} {m n p s u k L : ℕ}

def bumped (s : ℕ) (i : Fin (u+1)) :=
  Bits.adc (Nat.clog 2 (u+1)) i.val 0 s

theorem bumped_eq (hs : s ≤ 1) (i : Fin (u+1)) :
    bumped s i = (s+i.val,Nat.clog 2 (u+1)) := by
  have hi := i.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)
  rw [bumped,Bits.adc_spec _ _ 0 s hi (by positivity) (by omega),Nat.add_zero,Nat.add_comm i.val]

def shiftWord (hs : s ≤ 1) (hk : s+u ≤ k) : File I u → File I k × ℕ
  | .inl i => (.inl i,1)
  | .inr i =>
    let v := bumped s i
    have h : v.1 < k+1 := by
      simp only [v,bumped_eq hs]
      omega
    (.inr ⟨v.1,h⟩,v.2+1)

theorem shiftWord_spec (hs : s ≤ 1) (hk : s+u ≤ k) (i : File I u) :
    (shiftWord hs hk i).1 = shift k s i ∧ (shiftWord hs hk i).2 ≤ Nat.clog 2 (u+1)+1 := by
  cases i with
  | inl j => exact ⟨rfl,Nat.le_add_left _ _⟩
  | inr j =>
    have h : s+j.val < k+1 := by omega
    simp only [shiftWord,bumped_eq hs,shift,Tape.Formula.slot,Nat.mod_eq_of_lt h,le_refl,
      and_true]

def rate (m p L : ℕ) := max (Nat.clog 2 L+1) (2*label m p L)

theorem shift_rate (m p : ℕ) (hs : s ≤ 1) (hk : s+u ≤ k)
    (hL : k+1 ≤ L) (i : File I u) :
    (shiftWord hs hk i).2 ≤ rate m p L :=
  (shiftWord_spec hs hk i).2.trans (le_max_of_le_left
    (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega : u+1 ≤ L)) _))

theorem port_rate (I : Type) (h : ℕ) (hL : space m p k h+1 ≤ L) (i : Reg m p k) :
    (StoredNet.target I h i).2 ≤ rate m p L := by
  rw [StoredNet.target_eq]
  rw [space,StoredNumber.card] at hL
  exact le_max_of_le_right (StoredNet.portFee_le m p (by omega : k+1 ≤ L))

end DyadicRank.StoredSink.Links
