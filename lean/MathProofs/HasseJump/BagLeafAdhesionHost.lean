import MathProofs.HasseJump.BagGuideLayout

/-! # Finding an adhesion inside a local decomposition

The tree may span only a subset of the names. If a name of a clique
misses the root, it occurs in just one child. Every other member of
the clique occurs in that child as well. A pair witnessed outside that
child is already together at its root.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n : ℕ} {G : Fin n → Fin n → Bool} {S B : Area n}
  {g l r : GuideTree n} {x : Fin n}

def PairwiseHosted (S : Area n) (g : GuideTree n) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∃ W ∈ g.bags, a ∈ W ∧ b ∈ W

theorem root_mem_bags (g : GuideTree n) : g.bag ∈ g.bags := by
  cases g <;> simp [GuideTree.bag,GuideTree.bags]

private theorem to_child (pairs : PairwiseHosted S (.fork B l r))
    (mx : x ∈ S) (off : x ∉ B) (inside : x ∈ l.names)
    (lift : B ∩ l.names ⊆ l.bag) (meet : l.names ∩ r.names ⊆ B) :
    PairwiseHosted S l := by
  have sub : S ⊆ l.names := by
    intro a ma
    obtain ⟨W,m,u,v⟩ := pairs x mx a ma
    rcases mem_insert.mp m with rfl | h
    · exact (off u).elim
    rcases mem_union.mp h with hl | hr
    · exact GuideTree.subset_names_of_bag hl v
    exact (off (meet (mem_inter.mpr ⟨inside,GuideTree.subset_names_of_bag hr u⟩))).elim
  intro a ma b mb
  obtain ⟨W,m,u,v⟩ := pairs a ma b mb
  rcases mem_insert.mp m with rfl | h
  · exact ⟨_,root_mem_bags l,lift (mem_inter.mpr ⟨u,sub ma⟩),
      lift (mem_inter.mpr ⟨v,sub mb⟩)⟩
  rcases mem_union.mp h with hl | hr
  · exact ⟨W,hl,u,v⟩
  have back : S ∩ W ⊆ l.bag := by
    intro z mz
    obtain ⟨s,w⟩ := mem_inter.mp mz
    exact lift (mem_inter.mpr ⟨meet (mem_inter.mpr ⟨sub s,
      GuideTree.subset_names_of_bag hr w⟩),sub s⟩)
  exact ⟨_,root_mem_bags l,back (mem_inter.mpr ⟨ma,u⟩),back (mem_inter.mpr ⟨mb,v⟩)⟩

theorem PairwiseHosted.host (pairs : PairwiseHosted S g) (link : g.Linked) :
    ∃ W ∈ g.bags, S ⊆ W := by
  induction g with
  | tip B =>
    refine ⟨B,mem_singleton_self _,?_⟩
    intro a ma
    obtain ⟨W,m,u,_⟩ := pairs a ma a ma
    rw [show W = B from mem_singleton.mp m] at u
    exact u
  | fork B l r il ir =>
    by_cases sub : S ⊆ B
    · exact ⟨_,mem_insert_self _ _,sub⟩
    obtain ⟨x,mx,off⟩ := not_subset.mp sub
    obtain ⟨ll,lr,ul,ur,meet⟩ := link
    obtain ⟨W,m,u,_⟩ := pairs x mx x mx
    rcases mem_insert.mp m with rfl | h
    · exact (off u).elim
    rcases mem_union.mp h with hl | hr
    · obtain ⟨Q,q,s⟩ := il (to_child pairs mx off
        (GuideTree.subset_names_of_bag hl u) ul meet) ll
      exact ⟨Q,mem_insert_of_mem (mem_union_left _ q),s⟩
    have flip : PairwiseHosted S (.fork B r l) := by
      unfold PairwiseHosted at pairs ⊢
      rw [GuideTree.bags,union_comm]
      exact pairs
    obtain ⟨Q,q,s⟩ := ir (to_child flip mx off
      (GuideTree.subset_names_of_bag hr u) ur (by rw [inter_comm]; exact meet)) lr
    exact ⟨Q,mem_insert_of_mem (mem_union_right _ q),s⟩

theorem adhesion_host (link : g.Linked) (edges : g.Covers G) (sub : S ⊆ g.names)
    (cl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G a b = true) : ∃ W ∈ g.bags, S ⊆ W := by
  refine PairwiseHosted.host ?_ link
  intro a ma b mb
  by_cases eq : a = b
  · subst b
    obtain ⟨p,t,h,m⟩ := GuideTree.occurs (sub ma)
    exact ⟨_,GuideTree.at_bags g p t h (root_mem_bags t),m,m⟩
  exact edges a (sub ma) b (sub mb) (cl a ma b mb eq)

end HasseJump.Frontier.Detour.Leaf
