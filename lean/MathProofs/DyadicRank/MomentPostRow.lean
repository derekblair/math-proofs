import MathProofs.DyadicRank.MomentChoiceSurvey
import MathProofs.DyadicRank.MomentWireBlock

/-! Store all arities of a suspended left child in fields sized by
the actual clipping threshold. A zero threshold takes no cells. -/
noncomputable section
namespace DyadicRank.MomentPost
open Batch (bits)
open MomentChoice (entry_le table joinRow)
open MomentWire (Cells dump load word)
open MomentKey (Plan)
variable {n : ℕ}

def span (k t : ℕ) := (k+1)*bits t

def pack (k t : ℕ) (x : Array ℕ) :=
  Array.ofFn fun i : Fin (k+1) => Arena.narrow (bits t) x[i.val]!

def encode (k t : ℕ) (x : Array ℕ) := dump (word (bits t)) (pack k t x)

theorem encode_size (k t : ℕ) (x : Array ℕ) : (encode k t x).length = span k t := by
  simp only [encode,MomentWire.dump_size,pack,Array.size_ofFn,word,span]

def field (w : ℕ) (x : Array (Arena.Word w)) (i : ℕ) : ℕ :=
  if h : i < x.size then x[i].val else 0

theorem pack_field (k t : ℕ) (P : Plan n) {i : ℕ} (hi : i ≤ k) :
    field (bits t) (pack k t (table k t P)) i = (table k t P)[i]! := by
  have h : i < (pack k t (table k t P)).size := by
    rw [pack,Array.size_ofFn]
    exact Nat.lt_succ_of_le hi
  rw [field,dite_eq_left h]
  simp only [pack,Array.getElem_ofFn]
  exact Arena.narrow_ok _ _ ((entry_le t k P hi).trans_lt (Batch.lt_two_pow t))

def combine (k t b : ℕ) (s : Cells) (y : Array ℕ) :=
  let x := (load (word (bits t)) (k+1) s).1
  Array.ofFn fun i : Fin (k+1) =>
    let a := i.val
    let j := a-1
    joinRow t (b ^ MomentTrace.extra j)
      (field (bits t) x a) y[a]! (field (bits t) x j) y[j]!

theorem combine_eq (k t : ℕ) (D : MomentKey.Book n) (S : Finset (MomentKey.Key n))
    (l r : Plan n) :
    combine k t S.card (encode k t (table k t l)) (table k t r) =
      table k t (.fork D S l r) := by
  have h := MomentWire.load_dump (word (bits t)) (pack k t (table k t l)) []
  rw [show (pack k t (table k t l)).size = k+1 by simp [pack],List.append_nil] at h
  simp only [combine,encode,h,table]
  apply congrArg Array.ofFn
  funext i
  have hi := Nat.le_of_lt_succ i.isLt
  rw [pack_field k t l hi,pack_field k t l ((Nat.sub_le _ 1).trans hi)]

end DyadicRank.MomentPost
