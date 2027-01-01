import MathProofs.DyadicRank.StoredNumberSeed

/-! The seed and reset each touch every register. An adjoint query
uses one direct address computation and the pre-existing packed port. -/
noncomputable section
namespace DyadicRank.StoredNumber
open Arena (narrow)
open StoredJet (Site)
open Tape.Formula (slot)
open MomentPacked.Cursor (fill readAt)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p k : ℕ}

def init (A b : ℕ) (x : Reg n p k → ℕ) (d : Bank) :=
  let f := fun j : Addr n p k => narrow b (x (back j).1)
  let u := fill A 0 f d (Fintype.card (Reg n p k))
  (u.1,MomentStream.price A u + Fintype.card (Reg n p k)*backFee n p k)

def reset (n p k A b : ℕ) (d : Bank) :=
  let f := fun j : Addr n p k => narrow b (hot j).1
  let u := fill A 0 f d (Fintype.card (Reg n p k))
  (u.1,MomentStream.price A u + Fintype.card (Reg n p k)*hotFee n p k)

def read (A b : ℕ) (d : Bank) (i : Reg n p k) :=
  let u := readAt A 0 b (index i) d
  (u.1.val,MomentStream.price A u + (label i).2)

theorem init_eq (A b : ℕ) (x : Reg n p k → ℕ) (d : Bank) :
    let z := StoredFile.init A 0 b (move (perm n p k) x) d
    init A b x d = (z.1,z.2+Fintype.card (Reg n p k)*backFee n p k) := by
  simp only [init,StoredFile.init,back_perm,move]

theorem reset_eq (n p k A b : ℕ) (d : Bank) :
    let r := perm n p k (slot (Site n p) k 0)
    let z := StoredFile.init A 0 b (fun i => if i = r then 1 else 0) d
    reset n p k A b d = (z.1,z.2+Fintype.card (Reg n p k)*hotFee n p k) := by
  simp only [reset,StoredFile.init,hot_perm]

theorem read_eq (A b : ℕ) (d : Bank) (i : Reg n p k) :
    let z := StoredFile.read A 0 b d (perm n p k i)
    read A b d i = (z.1,z.2+labelFee n p k) := by
  simp only [read,StoredFile.read,at_perm,label_eq]

end DyadicRank.StoredNumber
