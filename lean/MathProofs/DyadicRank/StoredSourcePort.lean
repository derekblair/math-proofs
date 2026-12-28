import MathProofs.DyadicRank.StoredSourceTag

/-! Each source access includes a range check on the position.
The extra charges allow a word transfer and tag control. -/
noncomputable section
namespace DyadicRank.StoredSource
open Arena (Word)
open Batch (bits)
open Cache.Slots (transfer)
open MomentPacked (view edit)
open MomentPacked.Cursor (readAt writeAt get_eq set_eq)
open StoredBatch.Packed (access guard_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {A k n w : ℕ}

def put (A k n : ℕ) (i : Word (bits n)) (v : Word w) (d : Bank) :=
  let u := MomentStream.decode n i
  match u.1 with
  | none => (d,u.2)
  | some j =>
    let r := writeAt A k j v d
    (r.1,u.2+MomentStream.price A r+transfer (bits n) w+3)

def get (A k n w : ℕ) (i : Word (bits n)) (d : Bank) :=
  let u := MomentStream.decode n i
  match u.1 with
  | none => (Arena.narrow w 0,u.2)
  | some j =>
    let r := readAt A k w j d
    (r.1,u.2+MomentStream.price A r+transfer (bits n) w+3)

def unitFee (A n w : ℕ) := access A n w+transfer (bits n) w+3

theorem put_eq (ha : k+n*w < 2^A) (i : Word (bits n)) (hi : i.val < n)
    (v : Word w) (d : Bank) :
    put A k n i v d = (edit k (⟨i.val,hi⟩ : Fin n) v d,unitFee A n w) := by
  simp only [put,guard_eq,MomentLink.pointer,dite_eq_left hi,set_eq ⟨i.val,hi⟩ v d ha]
  <;> rfl

theorem get_eq_word (ha : k+n*w < 2^A) (i : Word (bits n)) (hi : i.val < n)
    (d : Bank) :
    get A k n w i d = (view k n w d ⟨i.val,hi⟩,unitFee A n w) := by
  simp only [get,guard_eq,MomentLink.pointer,dite_eq_left hi,get_eq ⟨i.val,hi⟩ d ha]
  <;> rfl

end DyadicRank.StoredSource
