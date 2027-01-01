import MathProofs.DyadicRank.MomentShoreAllowance
import MathProofs.DyadicRank.MomentShoreFormula

/-! Charge both gathers, the multiplication and the children. -/
noncomputable section
namespace DyadicRank.MomentShore
open Finset Tape.Formula
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]
variable {N : V → List V} {s t : Finset V} {A : Finset I} {a r : ℕ}

set_option maxHeartbeats 800000 in
theorem branch (h : (cut (Sparse.host N) s t).rank ≤ r)
    (g : (cut (Sparse.host N) t s).rank ≤ r) (d : ℕ)
    (ha : A.card = a+1) (B : Finset I) (hb : B ∈ A.powerset)
    (part : (I → Finset V) → Tape.Formula (I × V))
    (hp : ∀ u, (part u).size ≤ allowance (Fintype.card I) r d B.card +
      allowance (Fintype.card I) r d (A \ B).card + 1) :
    (gather (slates N s t B (A \ B)) part).size + 1 ≤
      (if B = ∅ then allowance (Fintype.card I) r d (a+1) +
        5*allowance (Fintype.card I) r d a else 0) +
      (if B = A then allowance (Fintype.card I) r d (a+1) +
        5*allowance (Fintype.card I) r d a else 0) +
      (4*fan (Fintype.card I) r+2)*allowance (Fintype.card I) r d a := by
  let k := Fintype.card I
  let X := allowance k r d (a+1)
  let Y := allowance k r d a
  have hy : 1 ≤ Y := allowance_pos _ _ _ _
  have he := partition (mem_powerset.mp hb)
  have hs : B.card + (A \ B).card = a+1 := by
    rw [← card_union_of_disjoint he.2,he.1,ha]
  have ht := Nat.succ_le_succ (size_gather_le (slates N s t B (A \ B)) part _ hp)
  by_cases he₀ : B = ∅ ∨ B = A
  · have hu : B = ∅ ∨ A \ B = ∅ := by
      rcases he₀ with e | e
      · exact .inl e
      · exact .inr (by rw [e,sdiff_self]; rfl)
    have hl := only_blank N s t hu
    have hz := allowance_mono k r d (Nat.zero_le a)
    have hw : allowance k r d B.card + allowance k r d (A \ B).card ≤ X+Y := by
      rcases hu with e|e
      · rw [e,card_empty] at hs ⊢
        rw [Nat.zero_add] at hs
        rw [hs,Nat.add_comm]
        exact Nat.add_le_add_left hz _
      · rw [e,card_empty] at hs ⊢
        rw [Nat.add_zero] at hs
        rw [hs]
        exact Nat.add_le_add_left hz _
    refine ht.trans (le_trans ?_ (show X+5*Y ≤ _ from ?_))
    · apply le_trans (Nat.succ_le_succ (Nat.add_le_add_left
        (Nat.mul_le_mul hl (Nat.succ_le_succ (Nat.succ_le_succ hw))) _))
      rw [Nat.one_mul]
      omega
    · rcases he₀ with e|e
      · rw [ite_eq_left e]
        exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
      · rw [ite_eq_left e]
        exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  · obtain ⟨hn,hn'⟩ := not_or.mp he₀
    have hc : A \ B ≠ ∅ := fun e => hn' (by rw [e,union_empty] at he; exact he.1)
    have h₁ := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    have h₂ := card_pos.mpr (nonempty_iff_ne_empty.mpr hc)
    have hw := Nat.add_le_add (allowance_mono k r d (show B.card ≤ a by omega))
      (allowance_mono k r d (show (A \ B).card ≤ a by omega))
    simp only [ite_eq_right hn,ite_eq_right hn',Nat.zero_add]
    exact ht.trans ((Nat.succ_le_succ (Nat.add_le_add_left
      (Nat.mul_le_mul (fan_le h g B (A \ B)) (Nat.succ_le_succ (Nat.succ_le_succ hw))) _)).trans
        (proper_cost hy))

end DyadicRank.MomentShore
