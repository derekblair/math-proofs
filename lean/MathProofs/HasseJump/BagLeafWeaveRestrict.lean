import MathProofs.HasseJump.BagLeafWeaveCopies

/-! # Active edges of a projected candidate -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n : ℕ} {G : Fin n → Fin n → Bool} {U S W F : Area n} {g : GuideTree n}
  {c : Config n} {p q : Slot n} {f h z : Area n → ℕ}

theorem restrict_mask (W : Area n) (sub : S ⊆ U) : (W ∩ U) ∩ S = W ∩ S := by
  rw [inter_assoc,inter_eq_right.mpr sub]

theorem restrict_edge (W F : Area n) (sub : S ⊆ U) :
    (F ∩ U) ∩ S ⊆ W ∩ U ↔ F ∩ S ⊆ W := by
  rw [restrict_mask F sub]
  exact ⟨fun a => a.trans inter_subset_left,
    fun a => subset_inter a (inter_subset_right.trans sub)⟩

theorem restrict_allow (U : Area n) (al : allows G univ W (row g) = true) :
    allows G U (W ∩ U) (g.bag ∩ U,g.names ∩ U) = true := by
  rw [allows,decide_eq_true_eq] at al ⊢
  constructor
  · intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨al.1 (mem_inter.mpr ⟨(mem_inter.mp a).1,(mem_inter.mp b).1⟩),
      (mem_inter.mp a).2⟩
  intro x hx y hy e
  obtain ⟨m,o⟩ := mem_sdiff.mp hx
  obtain ⟨r,s⟩ := mem_inter.mp m
  exact mem_inter.mpr ⟨al.2 x (mem_sdiff.mpr ⟨r,fun i => o (mem_inter.mpr ⟨i,s⟩)⟩)
    y (mem_univ _) e,hy⟩

theorem profile_top (S : Area n) (f : Area n → ℕ) (g : GuideTree n) :
    (profile S f g).mask = g.bag ∩ S ∧ load (some (profile S f g)) = f g.bag := by
  cases g with
  | tip => exact ⟨rfl,rfl⟩
  | fork B l r =>
    rw [profile]
    cases pruneAt S B l.names (profile S f l) <;>
      cases pruneAt S B r.names (profile S f r) <;> exact ⟨rfl,rfl⟩

theorem match_child (lift : W ∩ g.names ⊆ g.bag)
    (e : BelowSlot p (pruneAt S W g.names (profile S f g))) :
    Matches p (profile S f g) ∧ p.isSome = decide (¬ g.names ∩ S ⊆ W) := by
  unfold pruneAt at e
  split at e
  · rename_i off
    cases e
    have dead : live (profile S f g) = false := by
      rw [live_profile]
      have sub := (show g.names ∩ S ⊆ g.bag from (subset_inter off inter_subset_left).trans lift)
      simp [sub]
    refine ⟨?_,by simp [off]⟩
    cases eq : profile S f g with
    | tip => exact .off
    | fork => rw [eq] at dead; contradiction
  rename_i on
  cases e with
  | on h => exact ⟨.on h,by simp [on]⟩

theorem at_position (first : c.first ⊆ c.localBag) (second : c.second ⊆ c.localBag)
    (out : c.outgoing ⊆ c.localBag) (valid : Valid c.graph univ g)
    (room : Room c (g.bag ∩ c.localBag) (f g.bag) (h g.bag) (z g.bag)) :
    Position c (g.bag ∩ c.localBag) (g.names ∩ c.localBag)
      (profile c.first f g) (profile c.second h g) (profile c.outgoing z g) := by
  refine ⟨inter_subset_right,inter_subset_inter g.bag_subset_names subset_rfl,
    restrict_allow _ (child_valid valid.1 valid.2.1 inter_subset_left valid.2.2).2,
    (profile_top _ _ _).1.trans (restrict_mask _ first).symm,
    (profile_top _ _ _).1.trans (restrict_mask _ second).symm,
    (profile_top _ _ _).1.trans (restrict_mask _ out).symm,?_,?_,?_,?_,profile_padded _ _ _⟩
  · rw [(profile_top _ _ _).2,(profile_top _ _ _).2,(profile_top _ _ _).2]
    exact room
  all_goals
    rw [live_profile]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    exact not_congr (restrict_edge _ _ (by assumption)).symm

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
