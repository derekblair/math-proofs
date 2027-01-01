import MathProofs.DyadicRank.StoredBatchLoad

/-! Consecutive register words on a separate, possibly dirty bit
bank. The array in Image is a specification only. The physical
port starts with a register's finite address. -/
noncomputable section
namespace DyadicRank.StoredFile
open Arena (Word narrow)
open MomentPacked (view edit_spec)
open MomentPacked.Cursor (readAt writeAt get_eq set_eq)
open StoredBatch.Packed (port stop)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [Fintype I] {k b A : ℕ} {d : Bank} {r : Array (Word b)}

structure Image (I : Type) [Fintype I] (k : ℕ) (d : Bank) (r : Array (Word b)) : Prop where
  size : r.size = Fintype.card I
  room : stop k (Fintype.card I) b ≤ d.size
  atSlot : ∀ i : Fin (Fintype.card I), r[i.val]? =
    some (view k (Fintype.card I) b d i)

def read (A k b : ℕ) (d : Bank) (i : I) :=
  let y := readAt A k b (Fintype.equivFin I i) d
  (y.1.val,MomentStream.price A y)

def put (A k b : ℕ) (d : Bank) (i : I) (x : ℕ) :=
  let y := writeAt A k (Fintype.equivFin I i) (narrow b x) d
  (y.1,MomentStream.price A y)

theorem read_eq (h : Image I k d r) (ha : stop k (Fintype.card I) b < 2^A) (i : I) :
    read A k b d i = (Tape.Ram.read r i,port A (Fintype.card I) b) := by
  have hs : k+Fintype.card I*b < 2^A := ha
  simp only [read,Tape.Ram.read,get_eq (Fintype.equivFin I i) d hs,
    h.atSlot (Fintype.equivFin I i),Option.getD_some,MomentStream.price,port]

theorem put_spec (h : Image I k d r) (ha : stop k (Fintype.card I) b < 2^A) (i : I) (x : ℕ) :
    let y := put A k b d i x
    Image I k y.1 (Tape.Ram.set r i x) ∧ Window k (stop k (Fintype.card I) b) d y.1 ∧
      y.2 = port A (Fintype.card I) b := by
  let j := Fintype.equivFin I i
  have hs : k+Fintype.card I*b < 2^A := ha
  obtain ⟨hw,hv⟩ := edit_spec (a := d) (k := k) j (narrow b x) h.room
  simp only [put,set_eq (Fintype.equivFin I i) (narrow b x) d hs,Tape.Ram.set]
  refine ⟨⟨by rw [Array.size_setIfInBounds,h.size],h.room.trans_eq hw.size.symm,?_⟩,hw,rfl⟩
  intro l
  rw [hv]
  by_cases e : l = j
  · subst l
    rw [Function.update_self]
    exact Array.getElem?_setIfInBounds_self_of_lt (j.isLt.trans_eq h.size.symm)
  · have hne : (Fintype.equivFin I i).val ≠ l.val := fun he => e (Fin.ext he.symm)
    rw [Function.update_of_ne e,Array.getElem?_setIfInBounds_ne hne]
    exact h.atSlot l

end DyadicRank.StoredFile
