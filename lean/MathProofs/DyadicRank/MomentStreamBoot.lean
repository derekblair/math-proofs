import MathProofs.DyadicRank.MomentStreamFold

/-! Stamp initialization on arbitrary incoming bits. The cost
includes the multiply and addition for each field, even at base zero. -/
noncomputable section
namespace DyadicRank.MomentStream
open Arena (Word narrow_ok)
open Batch (bits lt_two_pow)
open MomentPacked (nullCode view seed_spec)
open MomentPacked.Cursor (fill columns set_eq seed_bill)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n A e m : ℕ} {a : Bank}

def fieldCost (A h : ℕ) := h*(A+2)+columns A h h

theorem fill_cost (ha : n*bits n < 2^A) (a : Bank) (hm : m ≤ n) :
    price A (fill A 0 (nullCode (n := n)) a m) = m*fieldCost A (bits n) := by
  have hk : 0+n*bits n < 2^A := by simpa using ha
  induction m with
  | zero => simp [price,fill]
  | succ j ih =>
    have hj : j < n := hm
    have h := ih (by omega)
    rw [fill,dite_eq_left hj]
    unfold price at h ⊢
    simp only [MomentPacked.Cursor.bind,set_eq _ _ _ hk]
    rw [Nat.succ_mul,← h,fieldCost]
    ring

def boot (A n : ℕ) (a : Bank) : State n A :=
  let v := fill A 0 (nullCode (n := n)) a n
  ⟨addr A 0,v.1,empty n,price A v + n*(bits n+2)⟩

def startCost (A h n : ℕ) := n*fieldCost A h+n*(h+2)

theorem boot_spec (ha : n*bits n < 2^A) (hb : n*bits n ≤ a.size) :
    Fresh (boot A n a).stamps (List.finRange n) ∧ (boot A n a).cost = startCost A (bits n) n := by
  have hk : 0+n*bits n < 2^A := by simpa using ha
  have hd : 0+n*bits n ≤ a.size := by simpa using hb
  have h := (seed_bill hk le_rfl (nullCode (n := n)) a).1
  obtain ⟨hw,hv,_⟩ := seed_spec (nullCode (n := n)) hd
  refine ⟨?_,by simp only [boot,fill_cost ha a le_rfl,startCost]⟩
  simp only [boot,h]
  refine ⟨by rw [hw.size]; exact hb,fun x _ y => ?_⟩
  rw [label,hv]
  have he : (nullCode y).val = n := narrow_ok _ _ (lt_two_pow n)
  rw [he]
  exact x.isLt.ne'

end DyadicRank.MomentStream
