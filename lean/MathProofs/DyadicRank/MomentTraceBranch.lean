import MathProofs.DyadicRank.MomentTraceSlates
import MathProofs.DyadicRank.MomentShoreFormula

/-! At a split every choice costs at most six times the smaller
budget per possible report, except that the two unsplit choices
also carry one full child each. -/
noncomputable section
namespace DyadicRank.MomentTrace
open Finset Tape.Formula
open MomentShore (slates only_blank partition)
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I]
variable {N : V → List V} {s t : Finset V} {A : Finset I} {a q : ℕ}

theorem proper {F Y : ℕ} (hf : 1 ≤ F) (hy : 1 ≤ Y) :
    1 + F * (Y+Y+1+1) + 1 ≤ 6*(F*Y) := by
  have hm : Y ≤ F*Y := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right Y hf
  have hb := Nat.mul_le_mul_left F (show Y+Y+1+1 ≤ 4*Y by omega)
  rw [show F*(4*Y) = 4*(F*Y) by ring] at hb
  omega

set_option maxHeartbeats 800000 in
theorem branch (h : (rows N s t).card ≤ q) (g : (rows N t s).card ≤ q)
    (d : ℕ) (ha : A.card = a+1) (B : Finset I) (hb : B ∈ A.powerset)
    (part : (I → Finset V) → Tape.Formula (I × V))
    (hp : ∀ u, (part u).size ≤ cap (Fintype.card I) q d B.card +
      cap (Fintype.card I) q d (A \ B).card + 1) :
    (gather (slates N s t B (A \ B)) part).size + 1 ≤
      (if B = ∅ then cap (Fintype.card I) q d (a+1) else 0) +
      (if B = A then cap (Fintype.card I) q d (a+1) else 0) +
      6*(factor q a * cap (Fintype.card I) q d a) := by
  let k := Fintype.card I
  let X := cap k q d (a+1)
  let Y := cap k q d a
  have hy : 1 ≤ Y := cap_pos _ _ _ _
  have he := partition (mem_powerset.mp hb)
  have hs : B.card + (A \ B).card = a+1 := by
    rw [← card_union_of_disjoint he.2,he.1,ha]
  have ht := Nat.succ_le_succ (size_gather_le (slates N s t B (A \ B)) part _ hp)
  by_cases hh : B = ∅ ∨ B = A
  · have hu : B = ∅ ∨ A \ B = ∅ := by
      rcases hh with e | e
      · exact .inl e
      · exact .inr (by rw [e,sdiff_self]; rfl)
    have hw : cap k q d B.card + cap k q d (A \ B).card ≤ X+Y := by
      have hz := cap_mono k q d (Nat.zero_le a)
      rcases hu with e|e
      · rw [e,card_empty] at hs ⊢
        rw [Nat.zero_add] at hs
        rw [hs,Nat.add_comm]
        exact Nat.add_le_add_left hz _
      · rw [e,card_empty] at hs ⊢
        rw [Nat.add_zero] at hs
        rw [hs]
        exact Nat.add_le_add_left hz _
    have hx : X ≤ (if B = ∅ then X else 0) + (if B = A then X else 0) := by
      rcases hh with e|e
      · rw [ite_eq_left e]
        exact Nat.le_add_right _ _
      · rw [ite_eq_left e]
        exact Nat.le_add_left _ _
    have hm : Y ≤ factor q a * Y := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right Y (factor_pos q a)
    refine ht.trans ((Nat.succ_le_succ (Nat.add_le_add_left
      (Nat.mul_le_mul (only_blank N s t hu) (Nat.succ_le_succ (Nat.succ_le_succ hw))) _)).trans ?_)
    rw [Nat.one_mul]
    exact (show 1+(X+Y+1+1)+1 ≤ X+6*(factor q a*Y) by omega).trans
      (Nat.add_le_add_right hx _)
  · obtain ⟨hn,hn'⟩ := not_or.mp hh
    have hc : A \ B ≠ ∅ := fun e => hn' (by rw [e,union_empty] at he; exact he.1)
    have h₁ := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    have h₂ := card_pos.mpr (nonempty_iff_ne_empty.mpr hc)
    have hw := Nat.add_le_add (cap_mono k q d (show B.card ≤ a by omega))
      (cap_mono k q d (show (A \ B).card ≤ a by omega))
    have hf := active_fan (a := a) h g B (A \ B) (by rw [he.1,ha])
      (show 0 < a by omega)
    simp only [ite_eq_right hn,ite_eq_right hn',Nat.zero_add]
    exact ht.trans ((Nat.succ_le_succ (Nat.add_le_add_left
      (Nat.mul_le_mul hf (Nat.succ_le_succ (Nat.succ_le_succ hw))) _)).trans
        (proper (factor_pos q a) hy))

end DyadicRank.MomentTrace
