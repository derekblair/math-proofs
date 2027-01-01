import MathProofs.DyadicRank.StoredLayerMap

/-! The proof that every address belongs to the file is erased.
There is no scan for a matching port and no assumption that the
number of input slots fits in a register label. -/
noncomputable section
namespace DyadicRank.StoredLayer
open Batch (bits lt_two_pow)
open StoredNumber (Reg Addr width word_val place back back_eq backFee unplace_place)
open MomentPacked.Cursor (readAt get_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p k d j : ℕ} {m : Bank} {f : Fin d → Reg n p k}

def fetch (j n p k : ℕ) (m : Bank) (i : Fin d) :=
  readAt (bits (top j n p k d)) j (width n p k) i m

theorem fetch_eq (h : image j f m) (i : Fin d) :
    let z := fetch j n p k m i
    z.1.val = (place (f i)).val ∧
      MomentStream.price (bits (top j n p k d)) z = unit j n p k d := by
  unfold image at h
  have he := get_eq (k := j) (w := width n p k) i m (lt_two_pow (top j n p k d))
  simp only [fetch,he,h,word_val,MomentStream.price,unit,StoredBatch.Packed.port,and_self]

def load (h : image j f m) (i : Fin d) :=
  let z := fetch j n p k m i
  let a : Addr n p k := ⟨z.1.val,by
    exact (fetch_eq h i).1.trans_lt (place (f i)).isLt⟩
  let r := back a
  (r.1,MomentStream.price (bits (top j n p k d)) z + r.2)

theorem load_eq (h : image j f m) (i : Fin d) :
    load h i = (f i,unit j n p k d + backFee n p k) := by
  have he := fetch_eq h i
  have ha : (⟨(fetch j n p k m i).1.val,he.1.trans_lt (place (f i)).isLt⟩ : Addr n p k) =
      place (f i) := Fin.ext he.1
  simp only [load,ha,back_eq,unplace_place,he.2]

end DyadicRank.StoredLayer
