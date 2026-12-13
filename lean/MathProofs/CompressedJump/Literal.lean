import MathProofs.CompressedJump.Greedy
import MathProofs.CompressedJump.Ranks

/-! # Attainment by the explicit, distinct-label rule -/
namespace CompressedJump.Priority

variable {α : Type*} [PartialOrder α] [DecidableLE α]

def Beats (r : α → Nat) (p : Option α) (a b : α) :=
  edge p b < edge p a ∨ (edge p b = edge p a ∧ r b ≤ r a)

theorem best (r : α → Nat) (p : Option α) (P : α → Prop) (w : List α)
    (a : α) (pa : P a) : ∃ b, P b ∧ Beats r p b a ∧ ∀ x ∈ w, P x → Beats r p b x := by
  classical
  induction w generalizing a with
  | nil => exact ⟨a,pa,.inr ⟨rfl,le_rfl⟩,by simp⟩
  | cons x w ih =>
    by_cases beat : P x ∧ Beats r p x a
    · obtain ⟨b,pb,bx,h⟩ := ih x beat.1
      refine ⟨b,pb,?_,?_⟩
      · have xa := beat.2
        unfold Beats at *
        omega
      · intro y hy py
        rcases List.mem_cons.mp hy with rfl | hy
        · exact bx
        · exact h y hy py
    · obtain ⟨b,pb,ba,h⟩ := ih a pa
      refine ⟨b,pb,ba,?_⟩
      intro y hy py
      rcases List.mem_cons.mp hy with rfl | hy
      · have bad : ¬ Beats r p y a := fun h => beat ⟨py,h⟩
        unfold Beats at *
        omega
      · exact h y hy py

theorem exists_greedy (r : α → Nat) (p : Option α) (w : List α) (h : Legal w) :
    ∃ u, u.Perm w ∧ Legal u ∧ Greedy r p u := by
  classical
  generalize hn : w.length = n
  induction n generalizing p w with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero hn
    subst w; exact ⟨[],.rfl,legal_nil,trivial⟩
  | succ n ih =>
    cases w with
    | nil => simp at hn
    | cons x w =>
      obtain ⟨a,ha,_,win⟩ := best r p (fun y => Available y (x :: w)) (x :: w) x (available_head h)
      have e := List.perm_cons_erase ha.1
      have len := Nat.succ.inj (e.symm.length_eq.trans hn)
      obtain ⟨u,eu,hu,gu⟩ := ih (some a) _ (h.sub List.erase_sublist) len
      have ep := (eu.cons a).trans e.symm
      refine ⟨a :: u, ep, legal_cons.mpr ⟨fun z hz => ha.2 z
        (ep.subset (List.mem_cons_of_mem _ hz)), hu⟩, ?_⟩
      rw [Greedy]
      refine ⟨fun b hb => win b (ep.subset hb.1) ?_,gu⟩
      exact ⟨ep.subset hb.1,fun y hy => hb.2 y (ep.symm.subset hy)⟩

/-- Every explicit extension admits numerical priorities and a greedy
maximizer. Moreover every legal greedy output with these priorities wins. -/
theorem literal_optimum (w : List α) (h : Legal w) (nd : w.Nodup) :
    ∃ r : α → Nat, Ranking r w ∧
      (∃ u, u.Perm w ∧ Legal u ∧ Greedy r none u) ∧
      ∀ u, u.Perm w → Legal u → Greedy r none u →
        ∀ v, v.Perm w → Legal v → jumps v ≤ jumps u := by
  classical
  obtain ⟨r,hr⟩ := exists_ranking w h
  refine ⟨r,hr,exists_greedy r none w h,?_⟩
  intro u eu hu gu v ev hv
  exact greedy_maximum r none u hu (eu.nodup_iff.mpr nd) (hr.perm eu) gu v hv (ev.trans eu.symm)

end CompressedJump.Priority
