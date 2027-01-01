import MathProofs.HasseJump.BagLeafWeaveRestrict

/-! # Projection onto a productive branch or an absent successor -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n : ℕ} {c : Config n} {g : GuideTree n}
  {S U W : Area n} {p q : Slot n} {f h z : Area n → ℕ}

def Responds (c : Config n) (f h z : Area n → ℕ) (g : GuideTree n) :=
  ∀ p q, Matches p (profile c.first f g) → Matches q (profile c.second h g) →
    Achieves c (g.bag ∩ c.localBag) (g.names ∩ c.localBag) p q (profile c.outgoing z g)

theorem prune_subset (sub : S ⊆ U) (off : g.names ∩ U ⊆ W ∩ U) :
    pruneAt S W g.names (profile S f g) = none := by
  have a : g.names ∩ S ⊆ W :=
    (inter_subset_inter subset_rfl sub).trans (off.trans inter_subset_left)
  exact ite_eq_left a

theorem restrict_prune (sub : S ⊆ U) (t : Target n) :
    pruneAt S (W ∩ U) (g.names ∩ U) t = pruneAt S W g.names t := by
  unfold pruneAt
  by_cases e : g.names ∩ S ⊆ W
  · rw [ite_eq_left e,ite_eq_left ((restrict_edge _ _ sub).mpr e)]
  rw [ite_eq_right e,ite_eq_right (mt (restrict_edge _ _ sub).mp e)]

theorem branch (first : c.first ⊆ c.localBag) (second : c.second ⊆ c.localBag)
    (out : c.outgoing ⊆ c.localBag)
    (al : allows c.graph univ W (row g) = true) (ih : Responds c f h z g)
    (a : BelowSlot p (pruneAt c.first W g.names (profile c.first f g)))
    (b : BelowSlot q (pruneAt c.second W g.names (profile c.second h g))) :
    ∃ x, Twig c (W ∩ c.localBag) (g.names ∩ c.localBag) x p q
      (pruneAt c.outgoing W g.names (profile c.outgoing z g)) := by
  by_cases off : g.names ∩ c.localBag ⊆ W ∩ c.localBag
  · rw [prune_subset first off] at a
    rw [prune_subset second off] at b
    rw [prune_subset out off]
    cases a
    cases b
    exact ⟨_,twig_blank c off⟩
  have lift : W ∩ g.names ⊆ g.bag := (of_decide_eq_true al).1
  obtain ⟨ma,la⟩ := match_child lift a
  obtain ⟨mb,lb⟩ := match_child lift b
  obtain ⟨x,m,mB,mF,ep,eq,hx⟩ := ih _ _ ma mb
  rw [← restrict_prune out,← mF]
  refine ⟨x,twig_keep m (by rw [mF]; exact off)
    (by rw [mB,mF]; exact restrict_allow _ al) ?_ ?_ ep eq hx⟩
  · rw [active,mF,la]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,decide_eq_true_eq,restrict_edge _ _ first])
  rw [active,mF,lb]
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,decide_eq_true_eq,restrict_edge _ _ second])

theorem stop_matches {B : Area n} {i : ℕ} (m : Matches p (.tip B i)) :
    follows p none none = true := by
  cases m with
  | off => rfl
  | on h => cases h; rfl

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
