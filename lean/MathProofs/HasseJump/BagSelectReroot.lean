import MathProofs.HasseJump.BagGuideTree

/-! # Exposing an arbitrary bag of a binary decomposition

Cut an edge into two rooted trees. Moving the cut into a child transfers
the old root and its other child to the exterior. The original root has
an empty exterior tip. Counts retain multiplicity, unlike the set of bags.
-/

namespace HasseJump.Frontier.Detour.Select.Fatness
open Finset Guide

variable {n : ℕ} {g e l r : GuideTree n} {Z W : Area n}

/-- Number of positions carrying a bag of exactly the given size. -/
def tally (m : ℕ) : GuideTree n → ℕ
  | .tip B => if B.card = m then 1 else 0
  | .fork B a b => (if B.card = m then 1 else 0) + tally m a + tally m b

/-- Across the cut, every shared name occurs at both ends of the edge. -/
def Adjacent (g e : GuideTree n) : Prop :=
  g.Linked ∧ e.Linked ∧ g.names ∩ e.names ⊆ g.bag ∧ g.names ∩ e.names ⊆ e.bag

theorem Adjacent.join (h : Adjacent g e) : (GuideTree.fork g.bag g e).Linked := by
  refine ⟨h.1, h.2.1, inter_subset_left, ?_, h.2.2.1⟩
  exact fun _ m => h.2.2.2 (mem_inter.mpr
    ⟨g.bag_subset_names (mem_inter.mp m).1, (mem_inter.mp m).2⟩)

theorem Adjacent.swap (h : Adjacent (.fork Z l r) e) : Adjacent (.fork Z r l) e := by
  obtain ⟨⟨ll,lr,zl,zr,both⟩,le,a,b⟩ := h
  refine ⟨⟨lr,ll,zr,zl,by rw [inter_comm]; exact both⟩,le,?_⟩
  rw [GuideTree.names, union_comm r.names]
  exact ⟨a,b⟩

theorem Adjacent.step (h : Adjacent (.fork Z l r) e) : Adjacent l (.fork Z r e) := by
  obtain ⟨⟨ll,lr,zl,zr,both⟩,le,a,b⟩ := h
  have bridge : l.names ∩ (GuideTree.fork Z r e).names ⊆ Z := by
    intro x hx
    obtain ⟨i,j⟩ := mem_inter.mp hx
    rcases mem_union.mp j with z | j
    · exact z
    rcases mem_union.mp j with y | y
    · exact both (mem_inter.mpr ⟨i,y⟩)
    exact a (mem_inter.mpr ⟨mem_union_right _ (mem_union_left _ i),y⟩)
  refine ⟨ll,⟨lr,le,zr,?_,?_⟩,?_,bridge⟩
  · exact fun _ m => b (mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp m).1,(mem_inter.mp m).2⟩)
  · exact fun _ m => a (mem_inter.mpr
      ⟨mem_union_right _ (mem_union_right _ (mem_inter.mp m).1),(mem_inter.mp m).2⟩)
  exact fun _ m => zl (mem_inter.mpr ⟨bridge m,(mem_inter.mp m).1⟩)

/-- No bag is gained or lost while moving the cut. -/
theorem expose (h : Adjacent g e) (m : W ∈ g.bags) :
    ∃ a b : GuideTree n, Adjacent a b ∧ a.bag = W ∧
      a.names ∪ b.names = g.names ∪ e.names ∧ a.bags ∪ b.bags = g.bags ∪ e.bags ∧
      ∀ j, tally j a + tally j b = tally j g + tally j e := by
  induction g generalizing e with
  | tip Z => exact ⟨_,_,h,(mem_singleton.mp m).symm,rfl,rfl,fun _ => rfl⟩
  | fork Z l r il ir =>
    rcases mem_insert.mp m with eq | m
    · exact ⟨_,_,h,eq.symm,rfl,rfl,fun _ => rfl⟩
    rcases mem_union.mp m with left | right
    · obtain ⟨a,b,adj,root,names,bags,counts⟩ := il h.step left
      refine ⟨a,b,adj,root,?_,?_,?_⟩
      · rw [names, GuideTree.names, GuideTree.names]; ac_rfl
      · rw [bags, GuideTree.bags, GuideTree.bags]
        ext x
        simp only [mem_union, mem_insert]
        tauto
      intro j
      rw [counts, tally, tally]
      omega
    obtain ⟨a,b,adj,root,names,bags,counts⟩ := ir h.swap.step right
    refine ⟨a,b,adj,root,?_,?_,?_⟩
    · rw [names, GuideTree.names, GuideTree.names]; ac_rfl
    · rw [bags, GuideTree.bags, GuideTree.bags]
      ext x
      simp only [mem_union, mem_insert]
      tauto
    intro j
    rw [counts, tally, tally]
    omega

/-- A new fork at the exposed edge duplicates the chosen bag. The
two subtrees together have exactly the original positive-size counts. -/
theorem reroot {G : Fin n → Fin n → Bool} (link : g.Linked) (all : g.names = univ)
    (edges : g.Covers G) (m : W ∈ g.bags) :
    ∃ a b : GuideTree n, a.bag = W ∧ (GuideTree.fork W a b).Linked ∧
      (GuideTree.fork W a b).names = univ ∧ (GuideTree.fork W a b).Covers G ∧
      a.bags ∪ b.bags = g.bags ∪ {∅} ∧
      ∀ j > 0, tally j a + tally j b = tally j g := by
  have start : Adjacent g (.tip ∅) := by
    exact ⟨link,trivial,by simp [GuideTree.names],by simp [GuideTree.names]⟩
  obtain ⟨a,b,adj,root,names,bags,counts⟩ := expose start m
  refine ⟨a,b,root,root ▸ adj.join,?_,?_,bags,?_⟩
  · rw [GuideTree.names, names, all, GuideTree.names, union_empty, union_eq_right.mpr (subset_univ _)]
  · intro u _ v _ edge
    obtain ⟨Q,mq,x,y⟩ := edges u (by rw [all]; exact mem_univ _) v
      (by rw [all]; exact mem_univ _) edge
    refine ⟨Q,mem_insert_of_mem ?_,x,y⟩
    rw [bags]
    exact mem_union_left _ mq
  intro j pos
  simpa [tally, Ne.symm (Nat.ne_of_gt pos)] using counts j

end HasseJump.Frontier.Detour.Select.Fatness
