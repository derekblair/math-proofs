import MathProofs.HasseJump.BagLeafAdhesionHost
import MathProofs.HasseJump.BagSelectReroot

/-! # Inserting a child decomposition at a host for its adhesion

Use the first host in preorder. Duplicating its bag makes room for
another child while retaining the original root and binary branching.
Only the names shared by the two trees need to be at the host.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n : ℕ} {S B : Area n} {g h t l r : GuideTree n}

def spliceAt (S : Area n) (h : GuideTree n) : GuideTree n → GuideTree n
  | .tip B => .fork B (.tip B) h
  | .fork B l r =>
    if S ⊆ B then .fork B (.fork B l r) h
    else if ∃ W ∈ l.bags, S ⊆ W then .fork B (spliceAt S h l) r
    else .fork B l (spliceAt S h r)

structure Spliced (g h t : GuideTree n) : Prop where
  linked : t.Linked
  root : t.bag = g.bag
  names : t.names = g.names ∪ h.names
  bags : t.bags = g.bags ∪ h.bags

private theorem at_root (link : g.Linked) (child : h.Linked) (share : g.names ∩ h.names ⊆ S)
    (here : S ⊆ g.bag) (up : S ⊆ h.bag) : Spliced g h (.fork g.bag g h) := by
  have adj : Select.Fatness.Adjacent g h := ⟨link,child,share.trans here,share.trans up⟩
  refine ⟨adj.join,rfl,?_,?_⟩
  · rw [GuideTree.names,union_eq_right.mpr (g.bag_subset_names.trans subset_union_left)]
  rw [GuideTree.bags,insert_eq_of_mem (mem_union_left _ (root_mem_bags g))]

private theorem below_left (link : (GuideTree.fork B l r).Linked)
    (share : (GuideTree.fork B l r).names ∩ h.names ⊆ S)
    (inside : S ⊆ l.names) (part : Spliced l h t) :
    (GuideTree.fork B t r).Linked := by
  obtain ⟨_,lr,ul,ur,meet⟩ := link
  have back : (GuideTree.fork B l r).names ∩ t.names ⊆ l.names := by
    intro x m
    obtain ⟨u,v⟩ := mem_inter.mp m
    rw [part.names] at v
    exact (mem_union.mp v).elim id fun i => inside (share (mem_inter.mpr ⟨u,i⟩))
  refine ⟨part.linked,lr,?_,ur,?_⟩
  · rw [part.root]
    intro x m
    obtain ⟨u,v⟩ := mem_inter.mp m
    exact ul (mem_inter.mpr ⟨u,back (mem_inter.mpr ⟨mem_union_left _ u,v⟩)⟩)
  intro x m
  obtain ⟨u,v⟩ := mem_inter.mp m
  exact meet (mem_inter.mpr ⟨back (mem_inter.mpr
    ⟨mem_union_right _ (mem_union_right _ v),u⟩),v⟩)

private theorem swap_linked (link : (GuideTree.fork B l r).Linked) :
    (GuideTree.fork B r l).Linked :=
  ⟨link.2.1,link.1,link.2.2.2.1,link.2.2.1,by rw [inter_comm]; exact link.2.2.2.2⟩

theorem spliceAt_spec (link : g.Linked) (child : h.Linked)
    (share : g.names ∩ h.names ⊆ S) (up : S ⊆ h.bag) (host : ∃ W ∈ g.bags, S ⊆ W) :
    Spliced g h (spliceAt S h g) := by
  induction g with
  | tip B =>
    obtain ⟨W,m,sub⟩ := host
    rw [show W = B from mem_singleton.mp m] at sub
    exact at_root link child share sub up
  | fork B l r il ir =>
    rw [spliceAt]
    by_cases here : S ⊆ B
    · rw [ite_eq_left here]
      exact at_root link child share here up
    rw [ite_eq_right here]
    by_cases left : ∃ W ∈ l.bags, S ⊆ W
    · rw [ite_eq_left left]
      have part := il link.1 (fun _ m => share (mem_inter.mpr
        ⟨mem_union_right _ (mem_union_left _ (mem_inter.mp m).1),(mem_inter.mp m).2⟩)) left
      obtain ⟨W,m,sub⟩ := left
      refine ⟨below_left link share (sub.trans (GuideTree.subset_names_of_bag m)) part,rfl,?_,?_⟩
      · rw [GuideTree.names,GuideTree.names,part.names]
        ac_rfl
      ext Q
      simp only [GuideTree.bags,part.bags,mem_insert,mem_union,or_assoc,or_comm,or_left_comm]
    rw [ite_eq_right left]
    have right : ∃ W ∈ r.bags, S ⊆ W := by
      obtain ⟨W,m,sub⟩ := host
      rcases mem_insert.mp m with rfl | h
      · exact (here sub).elim
      rcases mem_union.mp h with hl | hr
      · exact (left ⟨W,hl,sub⟩).elim
      exact ⟨W,hr,sub⟩
    have part := ir link.2.1 (fun _ m => share (mem_inter.mpr
      ⟨mem_union_right _ (mem_union_right _ (mem_inter.mp m).1),(mem_inter.mp m).2⟩)) right
    obtain ⟨W,m,sub⟩ := right
    have flip : (GuideTree.fork B r l).names ∩ h.names ⊆ S := by
      rw [GuideTree.names,union_comm r.names]
      exact share
    refine ⟨swap_linked (below_left (swap_linked link) flip
      (sub.trans (GuideTree.subset_names_of_bag m)) part),rfl,?_,?_⟩
    · rw [GuideTree.names,GuideTree.names,part.names]
      ac_rfl
    ext Q
    simp only [GuideTree.bags,part.bags,mem_insert,mem_union,or_comm,or_left_comm]

end HasseJump.Frontier.Detour.Leaf
