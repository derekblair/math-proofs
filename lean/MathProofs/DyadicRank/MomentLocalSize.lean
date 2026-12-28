import MathProofs.DyadicRank.MomentLocalBranch

/-! Sum the prices using the actual pair of descendant tables
at each split. No uniform alphabet bound is an assumption. -/
noncomputable section
namespace DyadicRank.MomentLocal
open Finset Tape.Formula
open MomentShore (build build_empty tip_size)
open MomentTrace (extra scale)
variable {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V]

theorem gather_sum (A : Finset I) (L R Z : ℕ) (hz : 1 ≤ Z)
    (cost : Finset I → ℕ) (h : ∀ B ∈ A.powerset, cost B ≤
      (if B = ∅ then R else 0) + (if B = A then L else 0) + 6*Z) :
    1 + ∑ B ∈ A.powerset, cost B ≤ L+R + scale (Fintype.card I)*Z := by
  have hu : A.powerset.card ≤ 2^Fintype.card I := by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (card_le_univ A)
  have hs : ∑ B ∈ A.powerset, cost B ≤ R+L+A.powerset.card*(6*Z) := by
    refine (sum_le_sum h).trans_eq ?_
    rw [sum_add_distrib,sum_add_distrib,sum_ite_eq' A.powerset ∅,sum_ite_eq' A.powerset A,
      ite_eq_left (mem_powerset.mpr (empty_subset A)),ite_eq_left (mem_powerset.mpr (Subset.refl A)),
      sum_const,Nat.nsmul_eq_mul]
  refine (Nat.add_le_add hz (hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _))).trans_eq ?_
  unfold scale
  ring

variable (N : V → List V) (E : I → I → Prop)

set_option maxHeartbeats 1400000 in
theorem build_size (d : ℕ) (vs : List V) (A : Finset I) (M : I → V → Prop)
    (hd : vs.length ≤ 2^d) :
    (build N E d vs A M).size ≤ budget N (Fintype.card I) d vs A.card := by
  induction d generalizing vs A M with
  | zero =>
    by_cases he : A = ∅
    · subst A
      rw [build_empty,size]
      exact budget_pos _ _ _ _ _
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    refine (tip_size N E _ A M (vs.toFinset_card_le.trans (by simpa using hd))).trans ?_
    refine le_trans ?_ (budget_mono N (Fintype.card I) 0 vs hp)
    simp only [budget,mass,growth,pow_one,Nat.mul_one,Nat.one_mul,scale]
    have : 0 < (2:ℕ)^Fintype.card I := by positivity
    omega
  | succ d ih =>
    by_cases he : A = ∅
    · subst A
      rw [build_empty,size]
      exact budget_pos _ _ _ _ _
    rw [pow_succ] at hd
    have h₁ : (left vs).length ≤ 2^d := by simp only [left,List.length_take]; omega
    have h₂ : (right vs).length ≤ 2^d := by simp only [right,List.length_drop]; omega
    let k := Fintype.card I
    let a := A.card-1
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    have ha : A.card = a+1 := by dsimp only [a]; omega
    have hy : 1 ≤ total N k d vs a :=
      (budget_pos N k d (left vs) a).trans (Nat.le_add_right _ _)
    have hz : 1 ≤ letters N vs ^ extra a * total N k d vs a :=
      Nat.mul_pos (pow_pos (letters_pos N vs) _) hy
    rw [build,ite_eq_right he,size_gather,ha]
    refine le_trans ?_ (budget_step N k d vs a)
    refine gather_sum A _ _ _ hz _ fun B hb => ?_
    refine branch N vs ha B hb (budget N k d (left vs)) (budget N k d (right vs))
      (fun _ _ h => budget_mono _ _ _ _ h) (fun _ _ h => budget_mono _ _ _ _ h) hy _ fun u => ?_
    rw [size]
    exact Nat.succ_le_succ (Nat.add_le_add (ih _ _ _ h₁) (ih _ _ _ h₂))

end DyadicRank.MomentLocal
