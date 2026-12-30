import MathProofs.DyadicRank.StoredBatchLoad

/-! A bounded comparison precedes each lookup or overwrite. Out of
range reads return none and writes leave the whole bank unchanged. -/
noncomputable section
namespace DyadicRank.StoredBatch.Packed
open Arena (Word)
open Batch (bits)
open Tape.Ram (Record Store addrBits)
open MomentPacked (edit_spec)
open MomentPacked.Cursor (readAt writeAt get_eq set_eq)
open MomentStream (price)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [Fintype I] {A k n b : ℕ} {d : Bank} {m : Store I b}

theorem guard_eq (n : ℕ) (i : Word (bits n)) :
    MomentStream.decode n i = (MomentLink.pointer n i,bits n) := by
  have h := TileController.below_spec _ _ _ i.isLt (Batch.lt_two_pow n)
  simp only [MomentStream.decode,MomentLink.pointer,h,decide_eq_true_eq]

def peek (I : Type) [Fintype I] (b A k n : ℕ) (i : Word (bits n)) (d : Bank) :
    Option (Record I b) × ℕ :=
  let p := MomentStream.decode n i
  match p.1 with
  | none => (none,p.2)
  | some j =>
    let y := readAt A k (stride b (addrBits I)) j d
    (some (decode I b y.1),p.2 + price A y)

def replace (A k n : ℕ) (i : Word (bits n)) (v : Record I b) (d : Bank) :=
  let p := MomentStream.decode n i
  match p.1 with
  | none => (d,p.2)
  | some j =>
    let y := writeAt A k j (encode v) d
    (y.1,p.2 + price A y)

def access (A n w : ℕ) := bits n + port A n w

theorem peek_spec (h : Image k n d m) (ha : stop k n (stride b (addrBits I)) < 2^A)
    (i : Word (bits n)) :
    let u := peek I b A k n i d
    u.1 = m[i.val]? ∧ u.2 ≤ access A n (stride b (addrBits I)) := by
  have hs : k+n*stride b (addrBits I) < 2^A := ha
  by_cases hi : i.val < n
  · let j : Fin n := ⟨i.val,hi⟩
    simp only [peek,guard_eq,MomentLink.pointer,dite_eq_left hi,get_eq ⟨i.val,hi⟩ d hs]
    exact ⟨(h.atSlot j).symm,le_rfl⟩
  · have ht : m.size ≤ i.val := h.size.trans_le (le_of_not_gt hi)
    simp only [peek,guard_eq,MomentLink.pointer,dite_eq_right hi,Array.getElem?_eq_none ht]
    exact ⟨trivial,Nat.le_add_right _ _⟩

theorem replace_spec (h : Image k n d m) (ha : stop k n (stride b (addrBits I)) < 2^A)
    (i : Word (bits n)) (v : Record I b) :
    let u := replace A k n i v d
    Image k n u.1 (m.setIfInBounds i.val v) ∧ Window k (stop k n (stride b (addrBits I))) d u.1 ∧
      u.2 ≤ access A n (stride b (addrBits I)) := by
  have hs : k+n*stride b (addrBits I) < 2^A := ha
  by_cases hi : i.val < n
  · let j : Fin n := ⟨i.val,hi⟩
    obtain ⟨hw,hv⟩ := edit_spec (a := d) (k := k) j (encode v) h.room
    simp only [replace,guard_eq,MomentLink.pointer,dite_eq_left hi,set_eq ⟨i.val,hi⟩ (encode v) d hs]
    refine ⟨⟨by rw [Array.size_setIfInBounds,h.size],h.room.trans_eq hw.size.symm,?_⟩,hw,le_rfl⟩
    intro l
    rw [hv]
    by_cases e : l = j
    · subst l
      rw [Function.update_self,readback]
      exact Array.getElem?_setIfInBounds_self_of_lt (hi.trans_eq h.size.symm)
    · have hne : i.val ≠ l.val := fun he => e (Fin.ext he.symm)
      rw [Function.update_of_ne e,Array.getElem?_setIfInBounds_ne hne]
      exact h.atSlot l
  · have ht : m.size ≤ i.val := h.size.trans_le (le_of_not_gt hi)
    simp only [replace,guard_eq,MomentLink.pointer,dite_eq_right hi,Array.setIfInBounds_eq_of_size_le ht]
    exact ⟨h,Window.refl _ _ _,Nat.le_add_right _ _⟩

end DyadicRank.StoredBatch.Packed
