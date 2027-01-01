import MathProofs.DyadicRank.MomentResidentRow

/-! The arithmetic takes both operands from consecutive images.
Only the last arity of the root is exported to the comparison. -/
noncomputable section
namespace DyadicRank.MomentResident
open Batch (bits)
open MomentChoice (table joinRow)
open MomentWire (Cells word load)
open MomentKey (Plan)
variable {n k : ℕ}

theorem decode_one (k t : ℕ) (x : Array ℕ) :
    load (word (bits t)) k (encode k t x) = (pack k t x,[]) := by
  simpa only [List.append_nil] using decode k t x []

def top (k t : ℕ) (s : Cells) := read t (load (word (bits t)) k s).1 k

theorem top_eq (t : ℕ) (P : Plan n) (hk : 1 ≤ k) :
    top k t (encode k t (table k t P)) = (table k t P)[k]! := by
  rw [top,decode_one]
  exact read_eq t P hk le_rfl

def combine (k t b : ℕ) (s : Cells) :=
  let a := load (word (bits t)) k s
  let x := a.1
  let y := (load (word (bits t)) k a.2).1
  Array.ofFn fun i : Fin (k+1) =>
    let j := i.val-1
    joinRow t (b ^ MomentTrace.extra j)
      (read t x i.val) (read t y i.val) (read t x j) (read t y j)

theorem combine_eq (t : ℕ) (D : MomentKey.Book n) (S : Finset (MomentKey.Key n))
    (l r : Plan n) (hk : 1 ≤ k) :
    combine k t S.card (encode k t (table k t l) ++ encode k t (table k t r)) =
      table k t (.fork D S l r) := by
  simp only [combine,decode,decode_one,table]
  apply congrArg Array.ofFn
  funext i
  have hi := Nat.le_of_lt_succ i.isLt
  have hj := (Nat.sub_le i.val 1).trans hi
  rw [read_eq t l hk hi,read_eq t r hk hi,read_eq t l hk hj,read_eq t r hk hj]

end DyadicRank.MomentResident
