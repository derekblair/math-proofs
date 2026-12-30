import MathProofs.DyadicRank.MomentLocalStep

/-! The two children can have very different prices. In particular
the two unsplit choices carry one full left and one full right price. -/
noncomputable section
namespace DyadicRank.MomentLocal
open Finset Tape.Formula
open MomentShore (slates only_blank partition)
open MomentTrace (extra active_bound)
variable {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V]
variable {A : Finset I} {a : ℕ}

set_option maxHeartbeats 1200000 in
theorem branch (N : V → List V) (vs : List V) (ha : A.card = a+1)
    (B : Finset I) (hb : B ∈ A.powerset) (L R : ℕ → ℕ)
    (hl : Monotone L) (hr : Monotone R) (hy : 1 ≤ L a + R a)
    (part : (I → Finset V) → Tape.Formula (I × V))
    (hp : ∀ u, (part u).size ≤ L B.card + R (A \ B).card + 1) :
    (gather (slates N (left vs).toFinset (right vs).toFinset B (A \ B)) part).size + 1 ≤
      (if B = ∅ then R (a+1) else 0) + (if B = A then L (a+1) else 0) +
      6*(letters N vs ^ extra a * (L a + R a)) := by
  let s := (left vs).toFinset
  let t := (right vs).toFinset
  have he := partition (mem_powerset.mp hb)
  have hs : B.card + (A \ B).card = a+1 := by
    rw [← card_union_of_disjoint he.2,he.1,ha]
  have hf : 0 < letters N vs ^ extra a := Nat.pow_pos (letters_pos N vs)
  have ht := Nat.succ_le_succ (size_gather_le (slates N s t B (A \ B)) part _ hp)
  by_cases hh : B = ∅ ∨ B = A
  · have hu : B = ∅ ∨ A \ B = ∅ := by
      rcases hh with h|h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    have hm : L a + R a ≤ letters N vs ^ extra a * (L a + R a) :=
      Nat.le_mul_of_pos_left _ hf
    refine ht.trans ((Nat.succ_le_succ (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (only_blank N s t hu)) _)).trans ?_)
    rw [Nat.one_mul]
    rcases hh with h|h
    · rw [ite_eq_left h,h,card_empty,sdiff_empty,ha]
      have := hl (Nat.zero_le a)
      omega
    · rw [ite_eq_left h,h,show A \ A = ∅ by simp,card_empty,ha]
      have := hr (Nat.zero_le a)
      omega
  · obtain ⟨hn,hb'⟩ := not_or.mp hh
    have hc : A \ B ≠ ∅ := fun e => hb' (by rw [e,union_empty] at he; exact he.1)
    have h₁ := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    have h₂ := card_pos.mpr (nonempty_iff_ne_empty.mpr hc)
    have hw := Nat.add_le_add (hl (show B.card ≤ a by omega))
      (hr (show (A \ B).card ≤ a by omega))
    have hu : (slates N s t B (A \ B)).card ≤ letters N vs ^ extra a := by
      refine (active_bound _ _ _ _ _).trans ?_
      rw [he.1,ha,extra,ite_eq_right (show a ≠ 0 by omega),MomentShore.colors,
        ite_eq_right (not_or.mpr ⟨hn,hc⟩)]
      exact le_rfl
    simp only [ite_eq_right hn,ite_eq_right hb',Nat.zero_add]
    exact ht.trans ((Nat.succ_le_succ (Nat.add_le_add_left
      (Nat.mul_le_mul hu (Nat.succ_le_succ (Nat.succ_le_succ
        (hw.trans (Nat.le_add_right _ (L a + R a)))))) _)).trans
        (MomentTrace.proper hf hy))

end DyadicRank.MomentLocal
