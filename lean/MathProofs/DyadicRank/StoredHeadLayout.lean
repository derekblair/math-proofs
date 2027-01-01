import MathProofs.DyadicRank.StoredHeadWrite

/-! The next row starts at the end cursor of its predecessor.
An earlier row survives every later write to the same bank. -/
noncomputable section
namespace DyadicRank.StoredHead
open Arena (Word)
open Batch (bits)
open MomentStream (Reads)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n A k l h : ℕ} {d e : Bank}

theorem preserve (hw : Window l h d e) (xs : List (Option (Fin n)))
    (hr : Reads A d k xs) (hk : k+xs.length*bits n ≤ l) : Reads A e k xs := by
  induction xs generalizing k with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul] at hk
    rw [Reads] at hr ⊢
    exact ⟨hr.1.trans_eq hw.size.symm,hr.2.1,
      (hw.read (Or.inl (by omega : k+bits n ≤ l))).trans hr.2.2.1,
      ih hr.2.2.2 (by omega)⟩

def Points (d : Bank) (c : Option (Word A)) (xs : List (Fin n)) :=
  ∃ k, c = addr A k ∧ Reads A d k (line xs)

variable {I : Type}

def cells (L : I → List (Fin n)) (is : List I) :=
  (is.map fun i => (line (L i)).length).sum

def lay [DecidableEq I] (L : I → List (Fin n)) :
    List I → Option (Word A) → Bank → Bank × (I → Option (Word A)) × ℕ
  | [], _, d => (d,fun _ => none,0)
  | i::is, c, d =>
    let a := write (line (L i)) c d
    let t := lay L is a.2.1 a.1
    (t.1,Function.update t.2.1 i c,a.2.2+t.2.2)

end DyadicRank.StoredHead
