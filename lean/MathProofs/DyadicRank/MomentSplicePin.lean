import MathProofs.DyadicRank.MomentSpliceRead
import MathProofs.DyadicRank.MomentIslandPin
import MathProofs.DyadicRank.SignedArray

/-! Switch control follows the same index equivalence as the
signed writer. It depends on the pinned vertex alone. -/
noncomputable section
namespace DyadicRank.MomentSplice
open Arena (Word)
open Cache (index readInts)
open MomentIsland (Closed part)
open Route (Input)
open Sieve.Pinned
variable {n p b : ℕ}

abbrev fields (n p : ℕ) := Fintype.card (Role p) * Fintype.card (Fin n)

theorem fields_eq (n p : ℕ) : fields n p = (2+p)*n := by
  simp only [fields,Role,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]

def switches (p : ℕ) (f : Fin n → Bool) (i : Fin (fields n p)) :=
  f (((index (Role p) (Fin n)).symm i).2)

theorem selected (f : Fin n → Bool) (x y : Array (Word (b+1)))
    (hx : x.size = fields n p) (hy : y.size = fields n p) (i : Role p) (a : Fin n) :
    readInts (Role p) (Fin n) (join (switches p f) x y) i a =
      if f a then readInts (Role p) (Fin n) y i a else readInts (Role p) (Fin n) x i a := by
  have hi := ((index (Role p) (Fin n)) (i,a)).isLt
  have hu := hi.trans_eq hx.symm
  have hv := hi.trans_eq hy.symm
  simp only [readInts,Matrix.of_apply,join,Array.getElem?_ofFn,dite_eq_left hi,Option.getD_some,
    Fin.eta,switches,Equiv.symm_apply_apply,atWord,Array.getElem?_eq_getElem hu,
    Array.getElem?_eq_getElem hv]
  cases f a <;> simp

theorem pins {N : Input n} {f : Fin n → Bool} (hc : Closed N f) (hp : 0 < p)
    (w : Rows n p) {x y : Array (Word (b+1))} (hx : x.size = fields n p)
    (hy : y.size = fields n p)
    (hl : readInts (Role p) (Fin n) x = Matrix.of (entry (part N f false) w))
    (hr : readInts (Role p) (Fin n) y = Matrix.of (entry (part N f true) w)) :
    readInts (Role p) (Fin n) (join (switches p f) x y) = Matrix.of (entry N w) := by
  ext i a
  rw [selected f x y hx hy,hl,hr]
  have he := MomentIsland.entry_eq hc hp w i a
  cases h : f a <;> rw [h] at he <;> exact he

end DyadicRank.MomentSplice
