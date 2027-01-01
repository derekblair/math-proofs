import MathProofs.DyadicRank.StoredPulseWord
import MathProofs.DyadicRank.StoredLayerRead

/-! One scratch cursor steps to a right argument and back. After
each completed formula it advances to the next destination. It
can hold the exclusive endpoint even at a power of two. -/
noncomputable section
namespace DyadicRank.StoredLayer
open Arena (Word narrow narrow_ok)
open Batch (bits lt_two_pow)
open StoredPulse (rise fall)
open StoredJet (Site)
open StoredNumber (Reg)
open StoredSink (State send)
open Tape (Gate)
open Tape.Formula (slot)
variable {I : Type} {k n p s t : ℕ}

def cursor (k s : ℕ) := narrow (bits (k+1)) s

theorem cursor_val (h : s ≤ k+1) : (cursor k s).val = s :=
  narrow_ok _ _ (h.trans_lt (lt_two_pow _))

theorem up_eq (h : s+1 ≤ k+1) : rise (cursor k s) = cursor k (s+1) := by
  rewrite [rise,Bits.adc_spec _ _ 0 1 (cursor k s).isLt (Nat.two_pow_pos _) (by decide),
    cursor_val (show s ≤ k+1 by omega),Nat.add_zero s]
  rfl

theorem down_eq (h : s+1 ≤ k+1) : fall (cursor k (s+1)) = cursor k s := by
  rw [fall,Radix.PrimeTape.retreat_succ _ _ (cursor_val h)]
  rfl

inductive Token (I : Type) where
  | lit (z : ℤ)
  | leaf (i : I)
  | up
  | join (mul : Bool)

abbrev Live (k t : ℕ) := Word (bits (k+1)) × State t

def step (A : ℕ) (f : I → Reg n p k) : Token I → Live k t → Live k t
  | .lit z, (b,x) => (b,send A (slot (Site n p) k b.val) (.const z) x)
  | .leaf i, (b,x) =>
    let j := slot (Site n p) k b.val
    (b,send A j (.mul j (f i)) (send A j (.const 1) x))
  | .up, (b,x) => (rise b,x)
  | .join m, (b,x) =>
    let c := fall b
    let i := slot (Site n p) k c.val
    let j := slot (Site n p) k b.val
    (c,send A i (if m then Gate.mul i j else Gate.add i j) x)

end DyadicRank.StoredLayer
