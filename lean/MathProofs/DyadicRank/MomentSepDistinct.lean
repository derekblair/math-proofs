import MathProofs.DyadicRank.MomentSepMarks

/-! One read, one set and one adder per occurrence even on
duplicates. An unmarked target supplies the carry-in. -/
noncomputable section
namespace DyadicRank.MomentSep.Marks
open Batch (bits)
open Finset
variable {n : ℕ} {a : Array Bool}

def touch (a : Array Bool) : List (Fin n) → Array Bool × ℕ × ℕ
  | [] => (a,0,0)
  | x :: xs =>
    let u := touch a xs
    let t := Bits.adc (bits n) u.2.1 0 (if peek u.1 x then 0 else 1)
    (u.1.setIfInBounds x.val true,t.1,u.2.2+2*(bits n+2)+t.2)

theorem count_lt (xs : List (Fin n)) : xs.toFinset.card < 2^bits n :=
  ((card_le_univ _).trans_eq (Fintype.card_fin n)).trans_lt (Batch.lt_two_pow n)

theorem bump (xs : List (Fin n)) (x : Fin n) (h : Image xs a) :
    Bits.adc (bits n) xs.toFinset.card 0 (if peek a x then 0 else 1) =
      ((x :: xs).toFinset.card,bits n) := by
  rw [h.2,List.toFinset_cons]
  by_cases he : x ∈ xs
  · have hm := List.mem_toFinset.mpr he
    rw [decide_eq_true he,ite_eq_left rfl,insert_eq_of_mem hm,
      Bits.adc_spec (bits n) xs.toFinset.card 0 0 (count_lt xs) (by positivity) (by decide),Nat.add_zero,Nat.add_zero]
  · have hm : x ∉ xs.toFinset := fun ht => he (List.mem_toFinset.mp ht)
    rw [ite_eq_right (mt of_decide_eq_true he),card_insert_of_notMem hm,
      Bits.adc_spec (bits n) xs.toFinset.card 0 1 (count_lt xs) (by positivity) (by decide),Nat.add_zero]

theorem distinct (xs : List (Fin n)) (ha : Image ([] : List (Fin n)) a) :
    Image xs (touch a xs).1 ∧ (touch a xs).2.1 = xs.toFinset.card ∧
      (touch a xs).2.2 = xs.length*(2*(bits n+2)+bits n) := by
  induction xs with
  | nil => exact ⟨ha,by simp [touch],by simp [touch]⟩
  | cons x xs ih =>
    obtain ⟨hs,hv,hc⟩ := ih
    simp only [touch]
    refine ⟨mark hs x,?_,?_⟩
    · rw [hv,bump xs x hs]
    · rw [hv,bump xs x hs,hc,List.length_cons,Nat.succ_mul,Nat.add_assoc]

end DyadicRank.MomentSep.Marks
