import MathProofs.DyadicRank.FlatReserve
import MathProofs.DyadicRank.MomentPackedField

/-! Generate the first address from the vertex word and the field width.
Increment a bounded cursor even on the final bit. The excluded end fits.
Base and stride are layout parameters. -/
noncomputable section
namespace DyadicRank.MomentPacked.Cursor
open Arena (Word narrow narrow_ok)
open Batch (bits)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr timesAddr
  timesAddr_eq addAddr addAddr_eq)
variable {n A k : ℕ}

def index (c : Option (Word A)) := (c.getD (narrow A 0)).val

theorem index_eq (hk : k < 2^A) : index (addr A k) = k := by
  simp only [index,addr,ite_eq_left hk,Option.getD_some,narrow_ok _ _ hk]

def setup (A h : ℕ) := h*(A+A)+A

def seek (A k w : ℕ) (i : Fin n) :=
  let t := timesAddr (addr A w) (bits n) i.val
  let z := addAddr (addr A k) t.1
  (z.1,t.2+z.2)

theorem seek_eq (A k w : ℕ) (i : Fin n) :
    seek A k w i = (addr A (k+i.val*w),setup A (bits n)) := by
  simp only [seek,timesAddr_eq A w _ _ (i.isLt.trans (Batch.lt_two_pow n)),
    addAddr_eq,setup]

def step (c : Option (Word A)) := addAddr c (addr A 1)

theorem step_eq (A k : ℕ) : step (addr A k) = (addr A (k+1),A) :=
  addAddr_eq A k 1

def columns (A h w : ℕ) := setup A h+w*A

theorem columns_le (A h w : ℕ) (hw : h ≤ w) (hp : 1 ≤ w) :
    columns A h w ≤ w*(4*A) := by
  have ha : A ≤ w*A := Nat.le_mul_of_pos_left _ hp
  have hb := Nat.mul_le_mul_right (A+A) hw
  unfold columns setup
  rw [Nat.mul_add w A A] at hb
  rw [Nat.mul_left_comm w 4]
  omega

end DyadicRank.MomentPacked.Cursor
