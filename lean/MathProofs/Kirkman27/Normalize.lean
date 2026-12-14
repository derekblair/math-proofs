import MathProofs.Kirkman27.Pure
import MathProofs.Kirkman27.Start0
import MathProofs.Kirkman27.Start24
import MathProofs.Kirkman27.Start48
import MathProofs.Kirkman27.Start72
import MathProofs.Kirkman27.Start96
import MathProofs.Kirkman27.Start120
import MathProofs.Kirkman27.Start144
import MathProofs.Kirkman27.Start168
import MathProofs.Kirkman27.Start192
import MathProofs.Kirkman27.Start200
import MathProofs.Kirkman27.Start224
import MathProofs.Kirkman27.Start248
import MathProofs.Kirkman27.Start272
import MathProofs.Kirkman27.Start296

namespace Kirkman27.Rotational

theorem alternatives {i : Nat} (h : i < 320) :
    change false i < i ∨ change true i < i ∨ Anchored i := by
  have test : allBelow (fun i => change false i < i || change true i < i ||
      i == 0 || i == 24 || i == 48 || i == 72 ||
      i == 96 || i == 120 || i == 144 || i == 168 ||
      i == 192 || i == 200 || i == 224 || i == 248 ||
      i == 272 || i == 296) 320 = true := by
    set_option maxHeartbeats 2000000 in decide +kernel
  have e := allBelow_get test i h
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,or_assoc] at e
  rcases e with a | a | rest
  · exact .inl a
  · exact .inr (.inl a)
  right
  right
  rcases rest with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start0
  · exact start24
  · exact start48
  · exact start72
  · exact start96
  · exact start120
  · exact start144
  · exact start168
  · exact start192
  · exact start200
  · exact start224
  · exact start248
  · exact start272
  · exact start296

/-- An arbitrary exact cover of the starter conditions is put into
coordinates in the table. No orbit numbers or automorphism-group
assumptions enter the descent. -/
theorem census (s : Nat) (hs : Cover starters s) :
    ∃ k, k < 821 ∧ Coordinates s (selected (code k)) ∧ Cover starters (selected (code k)) := by
  obtain ⟨i,hi,hp⟩ := hasPure hs
  induction i using Nat.strongRecOn generalizing s with
  | ind i ih =>
    have smaller (d : Bool) (e : change d i < i) :
        ∃ k, k < 821 ∧ Coordinates s (selected (code k)) ∧ Cover starters (selected (code k)) := by
      have hv := hit_image.mpr (n := 1640) (s := s) (f := change d)
        (i := change d i) ⟨i,by omega,hi,rfl⟩
      obtain ⟨k,hk,r,c⟩ := ih _ e _ (preserve d hs) hv (by omega)
      exact ⟨k,hk,.step d r,c⟩
    rcases alternatives hp with e|e|a
    · exact smaller false e
    · exact smaller true e
    by_cases e : ∃ j, Hit s j ∧ j < i
    · obtain ⟨j,hj,hji⟩ := e
      exact ih j hji s hs hj (by omega)
    obtain ⟨k,hk⟩ := a s hs hi (fun j hj => Nat.le_of_not_lt fun lt => e ⟨j,hj,lt⟩)
    simp only [listed,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hk
    exact ⟨k,hk.1,by rw [hk.2]; exact .same _,by rw [hk.2]; exact hs⟩

end Kirkman27.Rotational
