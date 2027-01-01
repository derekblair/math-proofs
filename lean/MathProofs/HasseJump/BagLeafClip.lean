import MathProofs.HasseJump.BagLeafDecision
import MathProofs.HasseJump.BagLeafGuideProject

/-! # Restricting partial leaf witnesses

Intersect every bag with a set containing the root bag. To preserve the
partial edge invariant it suffices to keep all neighbours of each name
that remains off the root. To preserve a target it suffices in addition
to keep the boundary names already present in the subtree.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide Select.Fatness

variable {n k i : ℕ} {G : Fin n → Fin n → Bool} {U A B C D F : Area n}
  {g : GuideTree n} {s : Target n}

def ClosedAt (G : Fin n → Fin n → Bool) (U B F : Area n) : Prop :=
  ∀ x ∈ F \ B, ∀ y, induced G U x y = true → y ∈ F

theorem Valid.closedAt (h : Valid G U g) : ClosedAt G U g.bag g.names := by
  intro x hx y e
  obtain ⟨W,m,_,hy⟩ := h.2.2 x hx y e
  exact GuideTree.subset_names_of_bag m hy

theorem clip_row (root : g.bag ⊆ D) (sub : D ⊆ g.names) :
    row (Select.Fatness.copy D ∅ g) = (g.bag,D) := by
  rw [row,copy_bag,copy_names,inter_empty,union_empty,union_empty,
    inter_eq_left.mpr root,inter_eq_right.mpr sub]

theorem Valid.clip (h : Valid G U g) (root : g.bag ⊆ D) (sub : D ⊆ g.names)
    (closed : ClosedAt G U g.bag D) : Valid G U (Select.Fatness.copy D ∅ g) := by
  have bag : (Select.Fatness.copy D ∅ g).bag = g.bag := (Prod.mk.inj (clip_row root sub)).1
  have names : (Select.Fatness.copy D ∅ g).names = D := (Prod.mk.inj (clip_row root sub)).2
  refine ⟨names.le.trans (sub.trans h.1),copy_linked _ _ h.2.1,?_⟩
  intro x hx y e
  rw [names,bag] at hx
  obtain ⟨xd,off⟩ := mem_sdiff.mp hx
  obtain ⟨W,m,a,b⟩ := h.2.2 x (mem_sdiff.mpr ⟨sub xd,off⟩) y e
  obtain ⟨R,r,keep⟩ := copy_bags D ∅ m
  rw [union_empty] at keep
  exact ⟨R,r,keep (mem_inter.mpr ⟨a,xd⟩),keep (mem_inter.mpr ⟨b,closed x hx y e⟩)⟩

theorem clip_choice (m : B ∈ choices U A k C i) (keep : B ∩ A ⊆ D) :
    B ∩ D ∈ choices U A k C i := by
  obtain ⟨sub,mask,load,cap⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp sub)),
    ?_,(card_le_card (sdiff_subset_sdiff inter_subset_left subset_rfl)).trans load,
    (card_le_card inter_subset_left).trans cap⟩
  rw [← mask]
  exact Subset.antisymm (inter_subset_inter inter_subset_left subset_rfl)
    (fun _ h => mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp h).1,keep h⟩,(mem_inter.mp h).2⟩)

theorem Fixed.clip (h : Fixed U A k s g) (keep : g.names ∩ A ⊆ D) :
    Fixed U A k s (Select.Fatness.copy D ∅ g) := by
  induction h with
  | tip m =>
    rw [Select.Fatness.copy,inter_empty,union_empty]
    exact .tip (clip_choice m keep)
  | fork m _ _ il ir =>
    rw [GuideTree.names,union_inter_distrib_right,union_inter_distrib_right] at keep
    rw [Select.Fatness.copy,inter_empty,union_empty]
    exact .fork (clip_choice m (subset_union_left.trans keep))
      (il (subset_union_left.trans (subset_union_right.trans keep)))
      (ir (subset_union_right.trans (subset_union_right.trans keep)))
  | @hide _ t u _ sm mask ih =>
    rw [GuideTree.names,union_inter_distrib_right,union_inter_distrib_right] at keep
    have eq : (Select.Fatness.copy D ∅ t).bag = t.bag ∩ D := by rw [copy_bag,inter_empty,union_empty]
    rw [Select.Fatness.copy,inter_empty,union_empty,← eq]
    refine .hide (ih (subset_union_left.trans (subset_union_right.trans keep))) (sm.project D) ?_
    rw [copy_names,union_empty,eq]
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mask (mem_inter.mpr ⟨(mem_inter.mp a).1,b⟩),(mem_inter.mp a).2⟩

theorem clip_target (sym : ∀ x y, G x y = G y x)
    (m : (B,F) ∈ targetRows G U A k s) (root : B ⊆ D) (sub : D ⊆ F)
    (keep : F ∩ A ⊆ D) (closed : ClosedAt G U B D) :
    (B,D) ∈ targetRows G U A k s := by
  obtain ⟨g,⟨u,e,f⟩,h,eq⟩ := (mem_fullRows sym).mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact (mem_fullRows sym).mpr ⟨_,⟨u,e,f.clip keep⟩,h.clip root sub closed,(clip_row root sub).symm⟩

theorem clip_hidden (sym : ∀ x y, G x y = G y x)
    (m : (B,F) ∈ targetRows G U A k s) (root : B ⊆ D) (sub : D ⊆ F)
    (closed : ClosedAt G U B D) : (B,D) ∈ hidden G U k := by
  obtain ⟨g,⟨_,_,f⟩,h,eq⟩ := (mem_fullRows sym).mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact (mem_hidden sym).mpr ⟨_,f.small.project D,h.clip root sub closed,(clip_row root sub).symm⟩

end HasseJump.Frontier.Detour.Leaf
