import MathProofs.DyadicRank.MomentPackedAddrCursor

/-! Copy a contiguous bit interval. Each step adds the local cursor
to the base, reads one bit, appends it at the local cursor, and
increments that cursor. The array reserves its capacity at entry.
The fee counts bus traffic, address columns and one step per bit. -/
noncomputable section
namespace DyadicRank.StoredArena
open Arena (Word narrow)
open MomentPacked.Cursor (index index_eq step step_eq)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr addAddr addAddr_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {A k j w : ℕ} {d : Bank}

structure Block (A : ℕ) where
  bank : Bank
  pos : Option (Word A)
  cost : ℕ

def bitFee (A : ℕ) := A + A + 2*(A+2) + 1

def put (d : Bank) (base : Option (Word A)) (z : Block A) : Block A :=
  let i := addAddr base z.pos
  let b := d[index i.1]?.getD (narrow 1 0)
  let t := step z.pos
  ⟨z.bank.push b,t.1,z.cost+(i.2+t.2+2*(A+2)+1)⟩

theorem put_eq (c : ℕ) (hd : k+j < d.size) (ha : k+j < 2^A) :
    put d (addr A k) ⟨d.extract k (k+j),addr A j,c⟩ =
      ⟨d.extract k (k+(j+1)),addr A (j+1),c+bitFee A⟩ := by
  simp only [put,addAddr_eq,index_eq ha,Array.getElem?_eq_getElem hd,Option.getD_some,
    step_eq,Array.push_extract_getElem,min_eq_left (Nat.le_add_right k j),bitFee,Nat.add_assoc]

def fill (d : Bank) (base : Option (Word A)) : ℕ → Block A → Block A
  | 0, z => z
  | w+1, z => fill d base w (put d base z)

theorem fill_eq (c : ℕ) (hd : k+(j+w) ≤ d.size) (ha : k+(j+w) < 2^A) :
    fill d (addr A k) w ⟨d.extract k (k+j),addr A j,c⟩ =
      ⟨d.extract k (k+(j+w)),addr A (j+w),c+w*bitFee A⟩ := by
  induction w generalizing j c with
  | zero => simp [fill]
  | succ w ih =>
    rw [fill,put_eq _ (by omega) (by omega),ih _ (by omega) (by omega)]
    rw [Nat.add_right_comm j 1 w,Nat.add_assoc j,Nat.succ_mul,Nat.add_right_comm c (bitFee A),
      Nat.add_assoc c]

def copy (d : Bank) (base : Option (Word A)) (w : ℕ) : Block A :=
  fill d base w ⟨Array.emptyWithCapacity w,addr A 0,0⟩

theorem copy_eq (hd : k+w ≤ d.size) (ha : k+w < 2^A) :
    copy d (addr A k) w = ⟨d.extract k (k+w),addr A w,w*bitFee A⟩ := by
  have h := fill_eq (j := 0) (w := w) (k := k) (A := A) (d := d) 0
    (by simpa using hd) (by simpa using ha)
  simpa only [copy,Array.emptyWithCapacity_eq,Nat.add_zero,Nat.zero_add,
    Array.extract_empty_of_stop_le_start le_rfl] using h

theorem copy_end (hd : k+w ≤ d.size) (ha : k+w < 2^A) :
    let z := copy d (addr A k) w
    z.bank.size = w ∧ index z.pos = w ∧ addAddr (addr A k) z.pos = (addr A (k+w),A) := by
  rw [copy_eq hd ha]
  exact ⟨by rw [Array.size_extract_of_le hd]; omega,index_eq (by omega),addAddr_eq _ _ _⟩

end DyadicRank.StoredArena
