import MathProofs.HasseJump.BagLeafNestedPrice
import MathProofs.HasseJump.BagLeafImprove

/-! # Invariance of an affordable least separation under improvement

Forcing may add an edge across the original open sides of a guide edge.
The ordered separation read at its empty-mask price stays exactly the
same whenever that price fits the forcing budget.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset Improve

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {D S L R : Area n} {s : Cut n}

theorem Sep.preserve (h : Sep G s) (small : cost s ≤ k) :
    Sep (improve G k) s := by
  refine ⟨h.cover,fun x y e => ?_⟩
  by_cases a : x ∈ s.2
  · exact .inl a
  right
  by_contra b
  have gap : Gap G k y x s.1 (univ \ s.2) := by
    refine ⟨b,mem_sdiff.mpr ⟨mem_univ _,a⟩,?_,?_⟩
    · exact fun u m v g => (h.edge u v g).resolve_left (mem_sdiff.mp m).2
    have eq : s.1 \ (univ \ s.2) = s.1 ∩ s.2 := by ext u; simp
    rw [eq]
    exact small
  exact b (gap.preserve.closed x gap.inside y e)

theorem Fits.forget_improvement (h : Fits (improve G k) L R s) :
    Fits G L R s :=
  ⟨⟨h.sep.cover,fun x y e => h.sep.edge x y (improve_iff.mpr (.inl e))⟩,h.left,h.right⟩

theorem Opt.preserve (h : Opt G L R s) (small : cost s ≤ k) :
    Opt (improve G k) L R s :=
  ⟨⟨h.fits.sep.preserve small,h.fits.left,h.fits.right⟩,
    fun t ht => h.low t ht.forget_improvement⟩

theorem First.preserve (h : First G L R s) (small : cost s ≤ k) :
    First (improve G k) L R s := by
  have ok := h.opt.preserve small
  refine ⟨ok,fun t ht => h.least t ⟨ht.fits.forget_improvement,fun u hu => ?_⟩⟩
  exact (ht.low s ok.fits).trans (h.opt.low u hu)

theorem choose_improve (small : price G D S ∅ ≤ k) :
    choose (improve G k) D S = choose G D S :=
  (choose_first _ _ _).unique ((choose_first G D S).preserve
    ((choose_cost G D S).le.trans small))

theorem price_improve (small : price G D S ∅ ≤ k) :
    price (improve G k) D S ∅ = price G D S ∅ := by
  rw [← choose_cost, choose_improve small, choose_cost]

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
