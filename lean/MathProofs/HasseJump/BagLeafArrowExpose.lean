import MathProofs.HasseJump.BagLeafArrowTree
import MathProofs.HasseJump.BagLeafTrim

/-! # An unrestricted row at every retained bag

Expose the chosen occurrence in the full tree, keeping all bags
including the hidden ones. Intersect it with the bag and one whole
component outside the bag. The result is a valid hidden row even
when some names of the component were previously retained.
-/

namespace HasseJump.Frontier.Detour.Leaf.Mark
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B : Area n}
  {g z : GuideTree n} {s : Target n} {x : Fin n}

structure Witness (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ)
    (s : Target n) (g z : GuideTree n) : Prop where
  fit : Fits U A k s g
  grafts : Grafts A k g z
  linked : z.Linked
  all : z.names = U
  edges : z.Covers G

theorem Witness.expose (w : Witness G U A k s g z) (m : B ∈ g.bags) :
    ∃ t, Small k t ∧ Valid G U t ∧ t.names = U ∧ t.bag = B := by
  have sm : Small k z := (fixed_iff.mpr ⟨g,w.fit,w.grafts⟩).small
  have host := w.grafts.subset m
  have sub : B ⊆ U := (GuideTree.subset_names_of_bag host).trans w.all.le
  have start : Select.Fatness.Adjacent z (.tip ∅) :=
    ⟨w.linked,trivial,by simp [GuideTree.names],by simp [GuideTree.names]⟩
  obtain ⟨l,r,adj,root,names,bags,_⟩ := Select.Fatness.expose start host
  have full : (GuideTree.fork B l r).names = U := by
    rw [GuideTree.names,names,w.all,GuideTree.names,union_empty,union_eq_right.mpr sub]
  refine ⟨.fork B l r,?_,⟨full.le,root ▸ adj.join,?_⟩,full,rfl⟩
  · intro Q h
    rcases mem_insert.mp h with rfl | j
    · exact sm _ host
    rw [bags] at j
    rcases mem_union.mp j with i | i
    · exact sm Q i
    rw [show Q = ∅ from mem_singleton.mp i,card_empty]
    exact Nat.zero_le _
  intro i _ j e
  obtain ⟨hi,hj,edge⟩ := induced_iff.mp e
  obtain ⟨Q,hq,u,v⟩ := w.edges i (w.all.symm ▸ hi) j (w.all.symm ▸ hj) edge
  refine ⟨Q,mem_insert_of_mem ?_,u,v⟩
  rw [bags]
  exact mem_union_left _ hq

theorem component_closed (sym : ∀ x y, G x y = G y x) (off : x ∉ B) :
    ClosedAt G U B (B ∪ sideOf (induced G U) univ B x) := by
  intro i hi j edge
  by_cases hit : j ∈ B
  · exact mem_union_left _ hit
  obtain ⟨m,absent⟩ := mem_sdiff.mp hi
  exact mem_union_right _ (sideOf_edge (induced_sym sym) edge
    ((mem_union.mp m).resolve_left absent) hit ⟨x,mem_sdiff.mpr ⟨mem_univ _,off⟩,rfl⟩)

theorem Witness.hide_row (sym : ∀ x y, G x y = G y x) (w : Witness G U A k s g z)
    (m : B ∈ g.bags) (hx : x ∈ U) (off : x ∉ B) :
    (B,B ∪ sideOf (induced G U) univ B x) ∈ hidden G U k := by
  obtain ⟨t,sm,v,all,root⟩ := w.expose m
  let D := B ∪ sideOf (induced G U) univ B x
  have keep : t.bag ⊆ D := root.le.trans subset_union_left
  have sub : D ⊆ t.names := by
    rw [all]
    exact union_subset ((GuideTree.subset_names_of_bag m).trans (fits_subset w.fit))
      (sideOf_induced_subset hx)
  have closed : ClosedAt G U t.bag D := by rw [root]; exact component_closed sym off
  refine (mem_hidden sym).mpr ⟨_,sm.project D,v.clip keep sub closed,?_⟩
  rw [clip_row keep sub,root]

end HasseJump.Frontier.Detour.Leaf.Mark
