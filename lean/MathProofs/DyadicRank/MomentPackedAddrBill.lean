import MathProofs.DyadicRank.MomentPackedAddrField

/-! Keep the actual address column tally in the third coordinate.
The probe count controls it even when subsequent accesses depend
on words just read. Value arithmetic remains in the packed ledger. -/
noncomputable section
namespace DyadicRank.MomentPacked.Cursor
open Arena (Word)
open Batch (bits)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {α β : Type} {n A k w c d : ℕ}

abbrev Meter (α : Type) := α × ℕ × ℕ

def bind (u : Meter α) (f : α → Meter β) : Meter β :=
  let v := f u.1
  (v.1,u.2.1+v.2.1,u.2.2+v.2.2)

def Bill (A : ℕ) (u : Meter α) (x : α) (c : ℕ) :=
  u.1 = x ∧ u.2.1 = c ∧ u.2.2 ≤ c*(4*A)

theorem Bill.next {u : Meter α} {x : α} {f : α → Meter β} {y : β}
    (h : Bill A u x c) (t : Bill A (f x) y d) :
    Bill A (bind u f) y (c+d) := by
  simp only [Bill,bind,h.1,h.2.1,Nat.add_mul]
  exact ⟨t.1,congrArg (c+·) t.2.1,Nat.add_le_add h.2.2 t.2.2⟩

theorem Bill.cost {u : Meter α} {x : α} (h : Bill A u x c) (e : c = d) :
    Bill A u x d := e ▸ h

theorem free (A : ℕ) (x : α) : Bill A (x,0,0) x 0 :=
  ⟨rfl,rfl,Nat.zero_le _⟩

theorem positive (i : Fin n) (hw : bits n ≤ w) : 1 ≤ w := by
  have he := Batch.lt_two_pow n
  have hi := i.isLt
  by_contra h
  rw [show bits n = 0 by omega,pow_zero] at he
  omega

theorem read_bill (hk : k+n*w < 2^A) (hw : bits n ≤ w) (i : Fin n) (a : Bank) :
    Bill A (readAt A k w i a) (view k n w a i) w := by
  rw [get_eq i a hk]
  exact ⟨rfl,rfl,columns_le _ _ _ hw (positive i hw)⟩

theorem write_bill (hk : k+n*w < 2^A) (hw : bits n ≤ w) (i : Fin n) (v : Word w) (a : Bank) :
    Bill A (writeAt A k i v a) (edit k i v a) w := by
  rw [set_eq i v a hk]
  exact ⟨rfl,rfl,columns_le _ _ _ hw (positive i hw)⟩

end DyadicRank.MomentPacked.Cursor
