import MathProofs.DyadicRank.StoredJetTape
import MathProofs.DyadicRank.StoredBiasWord

/-! Number the endpoint rows zero and one. All remaining rows are
middle roles in order. One subtraction by two returns a carry that
selects the branch. Only the low bit is needed for an endpoint. -/
namespace DyadicRank.StoredBias
open Sieve.Pinned (Role)
open Batch (bits lt_two_pow)
variable {p : ℕ}

def row : Role p → ℕ
  | .inl false => 0
  | .inl true => 1
  | .inr i => 2+i.val

theorem row_lt (i : Role p) : row i < 2+p := by
  cases i with
  | inl j => cases j <;> simp only [row] <;> omega
  | inr j => exact Nat.add_lt_add_left j.isLt _

def lower (p x : ℕ) :=
  let l := bits (2+p)
  Bits.adc l x (2^l-1-2) 1

theorem lower_eq (x : ℕ) (hx : x < 2+p) :
    lower p x = (x+(2^bits (2+p)-1-2)+1,bits (2+p)) := by
  have hl := lt_two_pow (2+p)
  exact Bits.adc_spec (bits (2+p)) x (2^bits (2+p)-1-2) 1
    (hx.trans hl) (by omega) (by decide)

theorem middle_lt {x : ℕ} (hx : x < 2+p) (hc : ¬ (lower p x).1 < 2^bits (2+p)) :
    (lower p x).1 % 2^bits (2+p) < p := by
  have hl := lt_two_pow (2+p)
  have hv : (lower p x).1 - 2^bits (2+p) < p := by
    rw [lower_eq x hx] at hc ⊢
    omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt hc),Nat.mod_eq_of_lt (hv.trans (by omega : p < 2^bits (2+p)))]
  exact hv

def lane (x : ℕ) (hx : x < 2+p) : Role p × ℕ :=
  let u := lower p x
  let r : Role p :=
    if hc : u.1 < 2^bits (2+p) then .inl (decide (x%2 = 1))
    else .inr ⟨u.1 % 2^bits (2+p),middle_lt hx hc⟩
  (r,u.2)

theorem lane_spec (i : Role p) : lane (row i) (row_lt i) = (i,bits (2+p)) := by
  have hl := lt_two_pow (2+p)
  have he := lower_eq _ (row_lt i)
  cases i with
  | inl j =>
    have hc : (lower p (row (.inl j : Role p))).1 < 2^bits (2+p) := by
      rw [he]
      cases j <;> simp only [row] <;> omega
    simp only [lane,dite_eq_left hc]
    rw [he]
    cases j <;> rfl
  | inr j =>
    have hc : ¬ (lower p (row (.inr j : Role p))).1 < 2^bits (2+p) := by
      rw [he]; simp only [row]; omega
    simp only [lane,dite_eq_right hc]
    have hf := congrArg Prod.snd he
    refine Prod.ext (congrArg Sum.inr (Fin.ext ?_)) hf
    change (lower p (row (.inr j : Role p))).1 % 2^bits (2+p) = j.val
    have hv : (lower p (row (.inr j : Role p))).1 - 2^bits (2+p) = j.val := by
      rw [he]; simp only [row]; omega
    rw [Nat.mod_eq_sub_mod (le_of_not_gt hc),hv,Nat.mod_eq_of_lt (j.isLt.trans (by omega : p < 2^bits (2+p)))]

end DyadicRank.StoredBias
