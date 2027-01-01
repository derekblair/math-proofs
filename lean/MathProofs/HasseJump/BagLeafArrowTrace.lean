import MathProofs.HasseJump.BagLeafArrowExpose

/-! # What remains after forgetting hidden branches

Each full bag leaves a trace inside a retained bag. A name lost in
the projection belongs to a component avoiding the boundary after
deletion of the bag from which its branch hung.
-/

namespace HasseJump.Frontier.Detour.Leaf.Mark
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B : Area n}
  {g z l r : GuideTree n} {s : Target n} {x : Fin n}

theorem included (d : Grafts A k g z) : g.names ⊆ z.names := by
  induction d with
  | tip => exact subset_rfl
  | fork _ _ il ir => exact union_subset_union subset_rfl (union_subset_union il ir)
  | hide _ _ _ ih => exact ih.trans (subset_union_left.trans subset_union_right)

theorem retained_link (d : Grafts A k g z) (link : z.Linked) : g.Linked := by
  induction d with
  | tip => trivial
  | hide _ _ _ ih => exact ih link.1
  | fork a b il ir =>
    obtain ⟨ll,lr,left,right,both⟩ := link
    rw [a.root] at left
    rw [b.root] at right
    exact ⟨il ll,ir lr,(inter_subset_inter subset_rfl (included a)).trans left,
      (inter_subset_inter subset_rfl (included b)).trans right,
      (inter_subset_inter (included a) (included b)).trans both⟩

theorem back_in (d : Grafts A k l g) (e : Grafts A k r z)
    (up : B ∩ g.names ⊆ g.bag) (both : g.names ∩ z.names ⊆ B)
    (hx : x ∈ B ∪ (l.names ∪ r.names)) (here : x ∈ g.names) : x ∈ l.names := by
  have go (h : x ∈ B) := l.bag_subset_names (d.root ▸ up (mem_inter.mpr ⟨h,here⟩))
  rcases mem_union.mp hx with h | h
  · exact go h
  exact (mem_union.mp h).elim id fun y => go (both (mem_inter.mpr ⟨here,included e y⟩))

theorem traces (d : Grafts A k g z) (link : z.Linked) :
    ∀ W ∈ z.bags, ∃ B ∈ g.bags, W ∩ g.names ⊆ B := by
  induction d with
  | tip => exact fun W m => ⟨W,m,inter_subset_left⟩
  | @fork B l r a b dl dr il ir =>
    obtain ⟨ll,lr,left,right,both⟩ := link
    intro W m
    rcases mem_insert.mp m with eq | side
    · exact ⟨B,mem_insert_self _ _,inter_subset_left.trans eq.le⟩
    rcases mem_union.mp side with i | i
    · obtain ⟨Q,j,h⟩ := il ll _ i
      refine ⟨Q,mem_insert_of_mem (mem_union_left _ j),?_⟩
      intro x hx
      obtain ⟨v,w⟩ := mem_inter.mp hx
      exact h (mem_inter.mpr ⟨v,back_in dl dr left both w (GuideTree.subset_names_of_bag i v)⟩)
    obtain ⟨Q,j,h⟩ := ir lr _ i
    refine ⟨Q,mem_insert_of_mem (mem_union_right _ j),?_⟩
    intro x hx
    obtain ⟨v,w⟩ := mem_inter.mp hx
    rw [GuideTree.names,union_comm l.names] at w
    rw [inter_comm] at both
    exact h (mem_inter.mpr ⟨v,back_in dr dl right both w (GuideTree.subset_names_of_bag i v)⟩)
  | @hide b t h old _ _ ih =>
    intro W m
    rcases mem_insert.mp m with eq | side
    · exact ⟨b.bag,root_mem_bags _,inter_subset_left.trans (eq.trans old.root).le⟩
    rcases mem_union.mp side with i | i
    · exact ih link.1 W i
    refine ⟨b.bag,root_mem_bags _,?_⟩
    intro x hx
    obtain ⟨a,y⟩ := mem_inter.mp hx
    exact old.root.le (link.2.2.2.2 (mem_inter.mpr ⟨included old y,GuideTree.subset_names_of_bag i a⟩))

theorem Witness.retained_edges (w : Witness G U A k s g z) : g.Covers G := by
  intro x a y b e
  obtain ⟨W,m,u,v⟩ := w.edges x (included w.grafts a) y (included w.grafts b) e
  obtain ⟨B,j,h⟩ := traces w.grafts w.linked W m
  exact ⟨B,j,h (mem_inter.mpr ⟨u,a⟩),h (mem_inter.mpr ⟨v,b⟩)⟩

theorem lost (sym : ∀ x y, G x y = G y x) (d : Grafts A k g z)
    (v : Valid G U z) (hx : x ∈ z.names) (miss : x ∉ g.names) :
    ∃ B ∈ g.bags, Disjoint (sideOf (induced G U) univ B x) A := by
  induction d with
  | tip => exact (miss hx).elim
  | fork _ _ il ir =>
    obtain ⟨_,l,r,_⟩ := (valid_fork sym).mp v
    rcases mem_union.mp hx with hit | h
    · exact (miss (mem_union_left _ hit)).elim
    rcases mem_union.mp h with m | m
    · obtain ⟨B,j,p⟩ := il l m fun a => miss (mem_union_right _ (mem_union_left _ a))
      exact ⟨B,mem_insert_of_mem (mem_union_left _ j),p⟩
    obtain ⟨B,j,p⟩ := ir r m fun a => miss (mem_union_right _ (mem_union_right _ a))
    exact ⟨B,mem_insert_of_mem (mem_union_right _ j),p⟩
  | @hide b t h old _ mask ih =>
    obtain ⟨_,l,_,_,a,_⟩ := (valid_fork sym).mp v
    have off : x ∉ t.bag := fun m => miss (b.bag_subset_names (old.root.le m))
    rcases mem_union.mp ((mem_union.mp hx).resolve_left off) with m | m
    · exact ih l m miss
    rw [allows,row,decide_eq_true_eq] at a
    have guard : Select.Guards (induced G U) h.names t.bag := by
      intro y hy j hj e
      by_cases atTop : y ∈ t.bag
      · exact .inl atTop
      obtain ⟨_,sub,edge⟩ := induced_iff.mp e
      exact (hj (a.2 y (mem_sdiff.mpr ⟨hy,atTop⟩) j sub edge)).elim
    refine ⟨t.bag,old.root.symm ▸ root_mem_bags b,disjoint_left.mpr ?_⟩
    intro y hy i
    exact (mem_sdiff.mp (sideOf_subset _ _ _ hy)).2 (mask
      (mem_inter.mpr ⟨Guide.Guards.confine guard m off hy,i⟩))

end HasseJump.Frontier.Detour.Leaf.Mark
