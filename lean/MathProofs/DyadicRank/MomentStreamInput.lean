import MathProofs.DyadicRank.MomentStreamTouch

/-! Each target and each terminator occupies one word. The machine
gets a bit bank, not the segmentation of that bank. -/
noncomputable section
namespace DyadicRank.MomentStream
open Arena (Word narrow_ok)
open Batch (bits lt_two_pow)
open MomentLink (address)
open MomentPacked.Cursor (pull pull_eq)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr addAddr addAddr_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank load)
open TileController (below below_spec)
variable {n A k : ℕ} {b : Bank}

def Reads (A : ℕ) (b : Bank) : ℕ → List (Option (Fin n)) → Prop
  | _, [] => True
  | k, u :: us => k+bits n ≤ b.size ∧ k+bits n < 2^A ∧
      load (bits n) k b = address u ∧ Reads A b (k+bits n) us

def decode (n : ℕ) (v : Word (bits n)) : Option (Fin n) × ℕ :=
  let t := below (bits n) v.val n
  (if h : t.1 = true then
    some ⟨v.val,by
      have he : t = (decide (v.val < n),bits n) := below_spec _ _ _ v.isLt (lt_two_pow n)
      rw [he] at h
      exact of_decide_eq_true h⟩
   else none,t.2)

theorem decode_eq (u : Option (Fin n)) : decode n (address u) = (u,bits n) := by
  cases u with
  | none =>
    have he : (address (n := n) none).val = n := narrow_ok _ _ (lt_two_pow n)
    simp [decode,below_spec _ _ _ (address (n := n) none).isLt (lt_two_pow n),he]
  | some y =>
    have he : (address (some y)).val = y.val := narrow_ok _ _ (y.isLt.trans (lt_two_pow n))
    simp [decode,below_spec _ _ _ (address (some y)).isLt (lt_two_pow n),he,y.isLt]

def readWord (n : ℕ) (b : Bank) (c : Option (Word A)) :=
  let t := pull (bits n) c b
  let d := decode n t.1
  let v := addAddr c (addr A (bits n))
  (d.1,v.1,price A t+v.2+d.2)

def inputCost (A h : ℕ) := h*(A+2)+h*A+A+h

theorem readWord_eq {u : Option (Fin n)} {us : List (Option (Fin n))}
    (hr : Reads A b k (u :: us)) :
    readWord n b (addr A k) = (u,addr A (k+bits n),inputCost A (bits n)) ∧
      Reads A b (k+bits n) us := by
  rw [Reads] at hr
  refine ⟨?_,hr.2.2.2⟩
  simp only [readWord,pull_eq b hr.2.1,hr.2.2.1,decode_eq,addAddr_eq,price,inputCost]

end DyadicRank.MomentStream
