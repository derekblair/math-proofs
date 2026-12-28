import MathProofs.DyadicRank.MomentShoreBranch

/-! No hypothesis on the walk volume, global neighborhoods or
weights is used. Both directions of the local cut are bounded. -/
noncomputable section
namespace DyadicRank.MomentShore
open Finset Tape.Formula
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
variable (N : V → List V) (E : I → I → Prop) {r : ℕ}

set_option maxHeartbeats 1200000 in
theorem build_size (d : ℕ) (vs : List V) (A : Finset I) (M : I → V → Prop)
    (h : bounded (Sparse.host N) r d vs) (hd : vs.length ≤ 2^d) :
    (build N E d vs A M).size ≤ allowance (Fintype.card I) r d A.card := by
  induction d generalizing vs A M with
  | zero =>
    by_cases he : A = ∅
    · subst A
      rw [build_empty,size]
      exact allowance_pos _ _ _ _
    exact (tip_size N E _ A M (vs.toFinset_card_le.trans (by simpa using hd))).trans
      (allowance_leaf _ _ (card_pos.mpr (nonempty_iff_ne_empty.mpr he)))
  | succ d ih =>
    by_cases he : A = ∅
    · subst A
      rw [build_empty,size]
      exact allowance_pos _ _ _ _
    obtain ⟨hx,hy,hl,hr⟩ := Sparse.split_bounds h
    rw [pow_succ] at hd
    have h₁ : (left vs).length ≤ 2^d := by simp only [left,List.length_take]; omega
    have h₂ : (right vs).length ≤ 2^d := by simp only [right,List.length_drop]; omega
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    have ha : A.card = A.card-1+1 := by omega
    rw [build,ite_eq_right he,size_gather,ha]
    refine sum_jobs A r d (A.card-1) _ fun B hb => ?_
    refine branch hx hy d ha B hb _ fun u => ?_
    rw [size]
    exact Nat.succ_le_succ (Nat.add_le_add (ih _ _ _ hl h₁) (ih _ _ _ hr h₂))

theorem formula_size (o : Order V) (h : bounded (Sparse.host N) r (depth o) o.vertices) :
    (formula N E o).size ≤ allowance (Fintype.card I) r (depth o) (Fintype.card I) := by
  unfold formula
  simpa only [card_univ] using build_size N E _ _ univ (fun _ _ => True) h
    (Nat.le_pow_clog (by decide) _)

end DyadicRank.MomentShore
