import MathProofs.DyadicRank.MomentTraceBranch

/-! Sum the two full children exactly once each. The exponent on
the local alphabet is the triangular number less one at nonzero arity. -/
noncomputable section
namespace DyadicRank.MomentTrace
open Finset Tape.Formula
open MomentShore (build build_empty tip_size formula)
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I]

theorem split_sum (A : Finset I) (q d a : ℕ) (cost : Finset I → ℕ)
    (h : ∀ B ∈ A.powerset, cost B ≤
      (if B = ∅ then cap (Fintype.card I) q d (a+1) else 0) +
      (if B = A then cap (Fintype.card I) q d (a+1) else 0) +
      6*(factor q a * cap (Fintype.card I) q d a)) :
    1 + ∑ B ∈ A.powerset, cost B ≤ cap (Fintype.card I) q (d+1) (a+1) := by
  let k := Fintype.card I
  let X := cap k q d (a+1)
  let Z := factor q a * cap k q d a
  have hu : A.powerset.card ≤ 2^k := by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (card_le_univ A)
  have hs : ∑ B ∈ A.powerset, cost B ≤ X+X+A.powerset.card*(6*Z) := by
    refine (sum_le_sum h).trans_eq ?_
    rw [sum_add_distrib,sum_add_distrib,sum_ite_eq' A.powerset ∅,sum_ite_eq' A.powerset A,
      ite_eq_left (mem_powerset.mpr (empty_subset A)),ite_eq_left (mem_powerset.mpr (Subset.refl A)),
      sum_const,Nat.nsmul_eq_mul]
  have hz : 1 ≤ Z := Nat.mul_le_mul (factor_pos q a) (cap_pos k q d a)
  refine (Nat.add_le_add hz hs).trans (le_trans ?_ (cap_step k q d a))
  calc
    _ ≤ Z + (X+X+2^k*(6*Z)) :=
      Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _) _
    _ = _ := by dsimp only [Z,X,scale]; ring

variable (N : V → List V) (E : I → I → Prop) {q : ℕ}

set_option maxHeartbeats 1200000 in
theorem build_size (d : ℕ) (vs : List V) (A : Finset I) (M : I → V → Prop)
    (h : Width N q d vs) (hd : vs.length ≤ 2^d) :
    (build N E d vs A M).size ≤ cap (Fintype.card I) q d A.card := by
  induction d generalizing vs A M with
  | zero =>
    by_cases he : A = ∅
    · subst A
      rw [build_empty,size]
      exact cap_pos _ _ _ _
    exact (tip_size N E _ A M (vs.toFinset_card_le.trans (by simpa using hd))).trans
      (cap_leaf _ _ (card_pos.mpr (nonempty_iff_ne_empty.mpr he)))
  | succ d ih =>
    by_cases he : A = ∅
    · subst A
      rw [build_empty,size]
      exact cap_pos _ _ _ _
    rw [Width,onCuts] at h
    obtain ⟨hx,hy,hl,hr⟩ := h
    rw [pow_succ] at hd
    have h₁ : (left vs).length ≤ 2^d := by simp only [left,List.length_take]; omega
    have h₂ : (right vs).length ≤ 2^d := by simp only [right,List.length_drop]; omega
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    have ha : A.card = A.card-1+1 := by omega
    rw [build,ite_eq_right he,size_gather,ha]
    refine split_sum A q d (A.card-1) _ fun B hb => ?_
    refine branch hx hy d ha B hb _ fun u => ?_
    rw [size]
    exact Nat.succ_le_succ (Nat.add_le_add (ih _ _ _ hl h₁) (ih _ _ _ hr h₂))

theorem formula_size [Fintype V] (o : Order V) (h : Width N q (depth o) o.vertices) :
    (formula N E o).size ≤ cap (Fintype.card I) q (depth o) (Fintype.card I) := by
  unfold formula
  simpa only [card_univ] using build_size N E _ _ univ (fun _ _ => True) h
    (Nat.le_pow_clog (by decide) _)

end DyadicRank.MomentTrace
