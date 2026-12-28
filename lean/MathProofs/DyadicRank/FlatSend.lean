import MathProofs.DyadicRank.FlatClaim
import MathProofs.DyadicRank.FlatRead
import MathProofs.DyadicRank.CompactOutput

/-! Read the current absolute location of the encoded page, resume
the signed calculation and close its gap in the shared bank. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Sieve Sieve.Pinned
open Sieve.Pinned.Discovery.Bitmap
open Sieve.Pinned.Discovery.Reservation (pay)
open Cache.Slots.Deferred.Direct
open Slab (Bank)
variable {k m c n p : ℕ} {a : Pool m c} {b : Bank}

def sendHere (k m c : ℕ) (b : Bank) (i : ℕ) (σ : PrimeTable.Screening)
    (M : ℕ) (w : Rows n p) (bill : ℕ × ℕ) (fee : ℕ) :=
  let v := reader k m c b i (pageWidth n)
  let d := retire k m c b i
  let y := v.1.bind fun x => resume (decodePage n x) 0 σ M w (Arena.narrow _ 0) bill
  ((y.map (pay (fee+v.2+d.2))).map (sendProfile M),d.1.2)

theorem Image.send_eq (h : Image k a b) (i : ℕ) (σ : PrimeTable.Screening)
    (M : ℕ) (w : Rows n p) (bill : ℕ × ℕ) (fee : ℕ) :
    let t := sendHere k m c b i σ M w bill fee
    let s := sendCompact a i σ M w bill fee
    t.1 = s.1 ∧ Changed k b t.2 s.2 := by
  obtain ⟨_,hp,e⟩ := h.retire_eq i
  refine ⟨?_,e⟩
  simp only [sendHere,sendCompact,h.reader_eq,hp]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
