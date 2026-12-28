import MathProofs.DyadicRank.FlatSupplySpace
import MathProofs.DyadicRank.FlatReserve

/-! Reserve before growing. From an empty bank the final replacement
has already initialized both slices. No clearing pass is needed. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {A k m c : ℕ} {b : Memory A}

theorem zero_slice {u : Bank} {n : ℕ} (hs : k+n ≤ u.size)
    (hz : ∀ i < u.size, u[i]? = some (narrow 1 0)) :
    Slice k (Slab.blank n).1 u := by
  rw [Slab.blank_eq]
  refine ⟨by simpa only [Array.size_replicate] using hs,?_⟩
  intro j hj
  rw [Array.size_replicate] at hj
  simp [hz (k+j) (by omega),Array.getElem?_replicate,hj]

theorem from_empty {t : ℕ} (r : Reached (empty A) (stop k m c) b t) :
    Sized b (stop k m c) ∧ Image k (boot m c).1 b.data := by
  have hs : stop k m c ≤ b.data.size := r.fits.trans_eq r.ready.size.symm
  have hz : ∀ i < b.data.size, b.data[i]? = some (narrow 1 0) :=
    fun i hi => r.ext.fresh i (Nat.zero_le _) hi
  have hd : k+m*cursorWidth c ≤ b.data.size := (Nat.le_add_right _ c).trans hs
  exact ⟨by simpa only [max_eq_right (Nat.zero_le _)] using r.sized (empty_sized A),
    ⟨(boot_spec m c).1,zero_slice hd hz,zero_slice (k := base k m c) (n := c) hs hz⟩⟩

def obtainBank (b : Memory A) (k m c : ℕ) : (Option (Word A) × Memory A) × ℕ :=
  let r := reserve A k m c
  match r.1 with
  | none => ((none,b),r.2)
  | some e =>
    let u := reach e (A+1) b
    ((some e,u.1),r.2+u.2)

theorem reject (b : Memory A) (hs : 2^A ≤ stop k m c) :
    obtainBank b k m c = ((none,b),reserveFee A k m c) := by
  unfold stop base at hs
  simp only [obtainBank,reserve_eq,ite_eq_right (not_lt.mpr hs)]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
