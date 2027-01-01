import MathProofs.HasseJump.BagLeafAdaptive

/-! # Reusing the same local certificates at every smaller budget

The improved graph loses edges as the budget increases. In particular
a certificate at the optimum suffices for all earlier trials, with no
monotonicity assumption on the heuristic that suggested the maps.
-/

namespace HasseJump.Frontier.Detour.Leaf.Improve
open Finset Guide

variable {n k w : ℕ} {G : Fin n → Fin n → Bool} {x y : Fin n} {d : GuideTree n}
  {maps : Area n → Fin n → Fin n}

theorem improve_antitone (le : k ≤ w) (edge : improve G w x y = true) :
    improve G k x y = true := by
  rw [improve_iff] at edge ⊢
  rcases edge with e | ⟨ne,h⟩
  · exact .inl e
  refine .inr ⟨ne,?_⟩
  cases q : forcedPair G k y x with
  | true => rfl
  | false =>
    obtain ⟨I,O,g⟩ := gap_of_false ne.symm q
    have big : Gap G w y x I O := ⟨g.out,g.inside,g.closed,g.size.trans le⟩
    exact (Bool.false_ne_true ((big.blocks ne.symm).symm.trans h)).elim

theorem checkAt_down (sym : ∀ a b, G a b = G b a) (le : k ≤ w)
    (pass : checkAt G w d maps = true) : checkAt G k d maps = true := by
  rw [checkAt,decide_eq_true_eq] at pass ⊢
  intro U m
  obtain ⟨con,lift⟩ := (checkMinor_iff (improve_sym sym)).mp (pass U m)
  apply (checkMinor_iff (improve_sym sym)).mpr
  constructor
  · intro z P start closed
    apply con z P start
    intro a ma b mb h e
    exact closed a ma b mb h (e.imp (improve_antitone le) (improve_antitone le))
  intro a ma b mb h
  obtain ⟨u,v,p,q,e⟩ := lift a ma b mb h
  exact ⟨u,v,p,q,improve_antitone le e⟩

theorem local_through (sym : ∀ a b, G a b = G b a) (pass : checkAt G w d maps = true)
    (le : k ≤ w) : adaptive G k d maps = stitchGuide G k d :=
  adaptive_local sym (checkAt_down sym le pass)

end HasseJump.Frontier.Detour.Leaf.Improve
