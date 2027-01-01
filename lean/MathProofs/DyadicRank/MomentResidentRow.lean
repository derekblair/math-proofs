import MathProofs.DyadicRank.MomentPostRow

/-! Arity zero duplicates arity one, even for an empty palette.
Keep only positive arities in the image of a nonempty row. -/
noncomputable section
namespace DyadicRank.MomentResident
open Batch (bits)
open MomentChoice (table read_row entry_le)
open MomentWire (Cells word dump load)
open MomentKey (Plan)
open MomentPost (field)
variable {n k : ℕ}

theorem first_eq (t : ℕ) (P : Plan n) (hk : 1 ≤ k) :
    (table k t P)[0]! = (table k t P)[1]! := by
  induction P with
  | tip S =>
    rw [table,getElem!_pos _ _ (by simp),getElem!_pos _ _ (by simpa using Nat.lt_succ_of_le hk)]
    simp
  | fork D S l r hl hr =>
    simp only [table]
    rw [read_row _ (Nat.zero_le k),read_row _ hk]
    change MomentChoice.joinRow t (S.card ^ MomentTrace.extra 0)
      (table k t l)[0]! (table k t r)[0]! (table k t l)[0]! (table k t r)[0]! =
      MomentChoice.joinRow t (S.card ^ MomentTrace.extra 0)
      (table k t l)[1]! (table k t r)[1]! (table k t l)[0]! (table k t r)[0]!
    rw [hl,hr]

def span (k t : ℕ) := k*bits t

def pack (k t : ℕ) (x : Array ℕ) :=
  Array.ofFn fun i : Fin k => Arena.narrow (bits t) x[i.val+1]!

def encode (k t : ℕ) (x : Array ℕ) := dump (word (bits t)) (pack k t x)

theorem encode_size (k t : ℕ) (x : Array ℕ) : (encode k t x).length = span k t := by
  simp only [encode,MomentWire.dump_size,pack,Array.size_ofFn,word,span]

theorem decode (k t : ℕ) (x : Array ℕ) (s : Cells) :
    load (word (bits t)) k (encode k t x ++ s) = (pack k t x,s) := by
  have h := MomentWire.load_dump (word (bits t)) (pack k t x) s
  rw [show (pack k t x).size = k by simp [pack]] at h
  exact h

def read (t : ℕ) (x : Array (Arena.Word (bits t))) (i : ℕ) := field (bits t) x (i-1)

theorem read_eq (t : ℕ) (P : Plan n) (hk : 1 ≤ k) {i : ℕ} (hi : i ≤ k) :
    read t (pack k t (table k t P)) i = (table k t P)[i]! := by
  have hj : i-1+1 ≤ k := by omega
  have h : i-1 < (pack k t (table k t P)).size := by
    rw [pack,Array.size_ofFn]
    exact hj
  rw [read,field,dite_eq_left h]
  simp only [pack,Array.getElem_ofFn]
  rw [Arena.narrow_ok _ _ ((entry_le t k P hj).trans_lt (Batch.lt_two_pow t))]
  cases i with
  | zero => exact (first_eq t P hk).symm
  | succ i => rfl

end DyadicRank.MomentResident
