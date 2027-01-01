import MathProofs.DyadicRank.MomentPackedAddrBits
import MathProofs.DyadicRank.MomentPackedPrice

/-! The same physical operations serve the tags, heads, links, sizes,
distinct arc totals and record totals. No dependence on the length of
an unused suffix enters the cursor width. -/
noncomputable section
namespace DyadicRank.MomentPacked.Cursor
open Arena (Word)
open Batch (bits)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank field_end)
variable {n k w A p : ℕ}

def readAt (A k w : ℕ) (i : Fin n) (a : Bank) :=
  let u := seek A k w i
  let z := pull w u.1 a
  (z.1,z.2.1,u.2+z.2.2)

def writeAt (A k : ℕ) (i : Fin n) (v : Word w) (a : Bank) :=
  let u := seek A k w i
  let z := push w u.1 v a
  (z.1,z.2.1,u.2+z.2.2)

theorem get_eq (i : Fin n) (a : Bank) (hk : k+n*w < 2^A) :
    readAt A k w i a = (view k n w a i,w,columns A (bits n) w) := by
  have hi := (field_end k w i.isLt).trans_lt hk
  simp only [readAt,seek_eq,pull_eq a hi,columns,view]

theorem set_eq (i : Fin n) (v : Word w) (a : Bank) (hk : k+n*w < 2^A) :
    writeAt A k i v a = (edit k i v a,w,columns A (bits n) w) := by
  have hi := (field_end k w i.isLt).trans_lt hk
  simp only [writeAt,seek_eq,push_eq v a hi,columns,edit]

theorem access (i : Fin n) (v : Word w) (a : Bank)
    (hk : k+n*w ≤ limit (room n p) n) (hw : bits n ≤ w) :
    let b := addr (bits n) p
    readAt b k w i a = (view k n w a i,w,columns b (bits n) w) ∧
    writeAt b k i v a = (edit k i v a,w,columns b (bits n) w) ∧
    columns b (bits n) w ≤ w*(4*b) := by
  have ht := address_lt n p _ hk
  have he := Batch.lt_two_pow n
  have hi := i.isLt
  have hp : 1 ≤ w := by
    by_contra h
    rw [show bits n = 0 by omega,pow_zero] at he
    omega
  exact ⟨get_eq i a ht,set_eq i v a ht,columns_le _ _ _ hw hp⟩

end DyadicRank.MomentPacked.Cursor
