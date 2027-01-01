import MathProofs.HasseJump.BagLeafLayoutGlue
import MathProofs.HasseJump.BagLeafLayoutResult

/-! # Testing all lower budgets on the same split pieces

One improvement at budget k suffices for every width threshold up
to k. A successful width test on all terminal pieces implies success
at the root by gluing. The other implication uses the composed maps.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset Guide Improve

variable {n k t : ℕ} {G H : Fin n → Fin n → Bool} {U : Area n}

theorem improve_trial (le : t ≤ k) :
    TreewidthLE (fun i j => improve G k i j = true) t ↔
      TreewidthLE (fun i j => G i j = true) t := by
  refine ⟨Exact.Completion.restrictWidth (fun _ _ e => improve_iff.mpr (.inl e)),?_⟩
  intro w
  apply Exact.Completion.restrictWidth (H := fun i j => improve G t i j = true) _ (improve_width.mpr w)
  intro x y e
  rcases improve_iff.mp e with old | ⟨ne,forced⟩
  · exact improve_iff.mpr (.inl old)
  refine improve_iff.mpr (.inr ⟨ne,?_⟩)
  cases h : forcedPair G t y x with
  | true => rfl
  | false =>
    obtain ⟨I,O,gap⟩ := gap_of_false ne.symm h
    have wide : Gap G k y x I O := ⟨gap.out,gap.inside,gap.closed,gap.size.trans le⟩
    exact (Bool.false_ne_true ((wide.blocks ne.symm).symm.trans forced)).elim

theorem Piece.width_of_terminal {H : Fin n → Fin n → Bool} {U : Area n}
    (p : Piece G H U) (sym : ∀ i j, G i j = G j i)
    (last : ∀ J V, Piece G J V → Exhausted J V →
      TreewidthLE (fun i j => induced J V i j = true) t) :
    TreewidthLE (fun i j => induced H U i j = true) t := by
  by_cases done : Exhausted H U
  · exact last H U p done
  unfold Exhausted at done
  push Not at done
  obtain ⟨X,E,h⟩ := done
  apply (h.width (p.project sym).1).mpr
  intro v mv
  exact Piece.width_of_terminal (.next p h mv) sym last
termination_by U.card
decreasing_by exact h.shrinks (p.project sym).1 mv

theorem terminal_width (sym : ∀ i j, G i j = G j i) (le : t ≤ k) :
    TreewidthLE (fun i j => G i j = true) t ↔
      ∀ J V, Piece (improve G k) J V → Exhausted J V →
        TreewidthLE (fun i j => induced J V i j = true) t := by
  rw [← improve_trial le]
  constructor
  · intro w J V p _
    obtain ⟨_,_,model⟩ := p.project (improve_sym sym)
    exact model.model.width (improve_sym sym) w
  intro last
  have w := Piece.width_of_terminal .root (improve_sym sym) last
  rwa [induced_univ] at w

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
