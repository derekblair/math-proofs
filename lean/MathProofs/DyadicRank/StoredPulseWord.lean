import MathProofs.DyadicRank.StoredOffsetTree
import MathProofs.DyadicRank.PrimeTape

/-! A right edge increments a single word. The matching return
decrements the word left by that child. No word is saved on entry
to a left child or to the argument of a negation. -/
noncomputable section
namespace DyadicRank.StoredPulse
open Arena (Word narrow narrow_ok)
open Batch (bits)
open StoredOffset (Frame push push_spec route)
open Radix.PrimeTape (retreat retreat_succ)
open Tape.Formula (File slot)
variable {k u v w : ℕ} {I : Type}

def rise (x : Word w) : Word w :=
  narrow w (Bits.adc w x.val 0 1).1

def fall (x : Word w) : Word w :=
  (retreat x).1.getD x

theorem stay (a : Frame k u) (h : 0+v ≤ u) :
    (push a (by decide : 0 ≤ 1) h).1.base = a.base :=
  Fin.ext (push_spec a (by decide : 0 ≤ 1) h).1

theorem rise_eq (a : Frame k u) (h : 1+v ≤ u) :
    rise a.base = (push a (by decide : 1 ≤ 1) h).1.base := by
  have he := (push_spec a (by decide : 1 ≤ 1) h).1
  have hb := he.symm.trans_lt (push a (by decide : 1 ≤ 1) h).1.base.isLt
  apply Fin.ext
  rw [rise,Bits.adc_spec _ _ 0 1 a.base.isLt (Nat.two_pow_pos _) (by decide),
    Nat.add_zero,narrow_ok _ _ hb,he]

theorem fall_eq (a : Frame k u) (h : 1+v ≤ u) :
    fall (push a (by decide : 1 ≤ 1) h).1.base = a.base := by
  rw [fall,retreat_succ _ _ (push_spec a (by decide : 1 ≤ 1) h).1]
  exact Fin.ext (narrow_ok _ _ a.base.isLt)

/-- Only the current offset, never a parent frame, is available. -/
def place (k : ℕ) (x : Word (bits k)) : File I u → File I k
  | .inl i => .inl i
  | .inr i => slot I k (Bits.adc (bits k) x.val i.val 0).1

theorem place_eq (a : Frame k u) :
    place (I := I) (u := u) k a.base = route a := by
  funext i
  rw [(StoredOffset.locate_spec a i).1]
  cases i with
  | inl i => rfl
  | inr i =>
    have hr := a.room
    have hi := (show i.val ≤ k by omega).trans_lt (Batch.lt_two_pow k)
    simp only [place,StoredBuild.Block.shift,Bits.adc_spec _ _ _ 0 a.base.isLt hi (by decide),Nat.add_zero]

end DyadicRank.StoredPulse
