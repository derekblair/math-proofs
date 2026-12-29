import MathProofs.DyadicRank.StoredPivotRounds
import MathProofs.DyadicRank.WordInverse
import MathProofs.DyadicRank.WordSum

/-! A sampled column is the sum of the hit columns of the current
transform. Read the hit list once and use the same order in every row. -/
noncomputable section
namespace DyadicRank.StoredWord
open Finset
open StoredPivot (hits sample Step)
variable {I J : Type} {q b : ℕ}

def digits (v : I → ZMod q) : I → ℕ := fun i => (v i).val

def record (e : Step I J (ZMod q)) : Step I J ℕ := ⟨e.row,e.col,digits e.norm⟩

variable [Fact q.Prime]

theorem find_eq (hq : q ≤ 2^b) (v : I → ZMod q) (xs : List I) :
    (Bits.pivotScan b xs (digits v)).1 = xs.find? (fun i => decide (v i ≠ 0)) := by
  rw [Bits.pivotScan_value b xs (digits v) (fun i _ => (v i).val_lt.trans_le hq)]
  have he : (fun i => decide (digits v i ≠ 0)) = (fun i => decide (v i ≠ 0)) := by
    funext i
    exact decide_eq_decide.mpr (by simp [digits,ZMod.val_eq_zero])
  rw [he]

variable [Fintype I]

def gather (b q : ℕ) (P : Matrix I I ℕ) (s : Finset I) :=
  let xs := s.toList
  let a := fun x => WordSieve.collect b q (xs.map fun k => (P x k,0))
  (fun x => (a x).1, ∑ x, (a x).2)

theorem gather_spec [LinearOrder J] (hq : q ≤ 2^b) (R : I → Finset J)
    (P : Matrix I I (ZMod q)) (j : J) :
    gather b q (Bits.words P) (hits R j) =
      (digits (sample R P j),Fintype.card I * ((hits R j).card * WordSieve.addCost b)) := by
  have he (x : I) :
      WordSieve.collect b q ((hits R j).toList.map fun k => (Bits.words P x k,0)) =
        ((sample R P j x).val,(hits R j).card * WordSieve.addCost b) := by
    rw [WordSieve.collect_spec b hq (P x) 0 (fun k => (Bits.words P x k,0)) (fun _ => rfl),
      Nat.zero_add,length_toList,sum_map_toList]
    rfl
  simp only [gather,he,sum_const,card_univ,smul_eq_mul,digits]

end DyadicRank.StoredWord
