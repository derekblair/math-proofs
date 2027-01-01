import MathProofs.DyadicRank.StoredTransitAddress
import MathProofs.DyadicRank.StoredSinkStream

/-! Translate all three fields, including the duplicate fields on a
literal. A local stop never becomes a caller record. Retain the
reference label allowance on the outgoing writer for comparison. -/
noncomputable section
namespace DyadicRank.StoredTransit
open Arena (Word)
open Radix.PrimeTape (splitWord split_concat)
open StoredNumber (Reg width encode labelFee)
open StoredSource (fields literal)
open StoredSink (State send pack_eq ports)
open StoredPad (space)
open StoredOffset (Frame)
open StoredBuild.Block (moveGate)
open Tape (Gate)
variable {m n p u h k b c t : ℕ}

def convert (d : Word c) (v : Word (StoredSource.width b)) :
    Option (Word (StoredSource.width c) × ℕ) :=
  let r := splitWord (3+b+b) b v
  let l := splitWord (3+b) b r.1
  let j := splitWord 3 b l.1
  if j.1.val = 5 then none
  else some (fields j.1 (offset d j.2) (offset d l.2) (offset d r.2),
    if j.1.val < 3 then 1 else 3)

theorem stop (d : Word c) (b : ℕ) :
    convert d (StoredSource.endWord b) = none := by
  simp only [convert,StoredSource.endWord,fields,split_concat]
  rfl

theorem convert_eq (n : ℕ) (a : Frame k (space m p u h)) (i : Reg m p u)
    (g : Gate (Reg m p u)) :
    convert (origin n p k a.base) (encode i g) =
      some (encode (dest n a i) (moveGate (dest n a) g),ports g) := by
  cases g with
  | const z =>
    have hl : (literal z).val < 3 := by
      unfold literal
      split
      · decide
      · split <;> decide
    have hs : (literal z).val ≠ 5 := by omega
    simp only [encode,convert,fields,split_concat,offset_eq,moveGate,ports,
      ite_eq_right hs,ite_eq_left hl]
  | add x y => simp only [encode,convert,fields,split_concat,offset_eq,moveGate,ports]; rfl
  | mul x y => simp only [encode,convert,fields,split_concat,offset_eq,moveGate,ports]; rfl

def put (A n p k : ℕ) (v : Word (StoredSource.width (width n p k)) × ℕ)
    (s : State t) : State t :=
  let z := StoredSource.push A 0 t s.pos v.1 s.bank
  ⟨z.1,z.2.1,s.cost+v.2*labelFee n p k+z.2.2⟩

theorem put_eq (A n : ℕ) (a : Frame k (space m p u h)) (i : Reg m p u)
    (g : Gate (Reg m p u)) (s : State t) :
    put A n p k (encode (dest n a i) (moveGate (dest n a) g),ports g) s =
      send A (dest n a i) (moveGate (dest n a) g) s := by
  have he : ports (moveGate (dest n a) g) = ports g := by cases g <;> rfl
  simp only [put,send,pack_eq,he]

end DyadicRank.StoredTransit
