import MathProofs.DyadicRank.StoredFileImage

/-! Initialize every register once per pass. Packing and decoding
refer to the same finite numbering in both directions. -/
noncomputable section
namespace DyadicRank.StoredFile
open Arena (narrow)
open MomentPacked (seed seed_spec view)
open MomentPacked.Cursor (fill)
open StoredBatch.Packed (port stop copy_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [Fintype I] {k b A : ℕ} {d : Bank}

def init (A k b : ℕ) (x : I → ℕ) (d : Bank) :=
  let m := Fintype.card I
  let f := fun j => narrow b (x ((Fintype.equivFin I).symm j))
  let y := fill A k f d m
  (y.1,MomentStream.price A y)

theorem init_spec (x : I → ℕ) (ha : stop k (Fintype.card I) b < 2^A)
    (hd : stop k (Fintype.card I) b ≤ d.size) :
    let y := init A k b x d
    Image I k y.1 (Tape.Ram.pack b x) ∧ Window k (stop k (Fintype.card I) b) d y.1 ∧
      y.2 = Fintype.card I * port A (Fintype.card I) b := by
  let m := Fintype.card I
  let f := fun j => narrow b (x ((Fintype.equivFin I).symm j))
  obtain ⟨hw,hv,_⟩ := seed_spec (k := k) (a := d) f hd
  dsimp only [init]
  rw [copy_eq ha f d m le_rfl]
  refine ⟨⟨by rw [Tape.Ram.pack,Array.size_ofFn],hd.trans_eq hw.size.symm,?_⟩,hw,?_⟩
  · intro i
    change (Array.ofFn f)[i.val]? = some (view k m b (seed k f d).1 i)
    have hi : i.val < (Array.ofFn f).size := by rw [Array.size_ofFn]; exact i.isLt
    rw [hv,Array.getElem?_eq_getElem hi,Array.getElem_ofFn]
  · dsimp only [MomentStream.price,port]
    ring

end DyadicRank.StoredFile
