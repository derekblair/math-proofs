import MathProofs.HasseJump.BagLeafHidden
import MathProofs.HasseJump.BagSelectCopies
import MathProofs.HasseJump.BagSelectReroot
import MathProofs.HasseJump.BagSelectToForest

/-! # Restriction to a leaf with a prescribed interface

First expose a bag containing the interface. Then copy just the names in
the leaf, taking the separator in the copying operation to be empty.
No bound on the size of the original guide leaf is needed.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide Select.Fatness

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U P W : Area n} {g : GuideTree n}

theorem Small.project (s : Small k g) (U : Area n) :
    Small k (Select.Fatness.copy U ∅ g) := by
  intro B m
  obtain ⟨p,b,h,eq⟩ := GuideTree.position_of_bag m
  rw [copy_at] at h
  cases e : g.at p with
  | none => simp [e] at h
  | some t =>
    rw [e,Option.map_some] at h
    have same := Option.some.inj h
    rw [← eq,← same,copy_bag,inter_empty,union_empty]
    exact (card_le_card inter_subset_left).trans (s _ (GuideTree.bag_at e))

theorem project_leaf (link : g.Linked) (all : g.names = univ) (edges : g.Covers G)
    (small : Small k g) (root : P ⊆ g.bag) (U : Area n) :
    ∃ t : GuideTree n, t.Linked ∧ t.names = U ∧ t.Covers G ∧ Small k t ∧
      P ∩ U ⊆ t.bag := by
  have names : (Select.Fatness.copy U ∅ g).names = U := by
    rw [copy_names,all,union_empty,univ_inter]
  refine ⟨_,copy_linked U ∅ link,names,?_,small.project U,?_⟩
  · intro x hx y hy e
    rw [names] at hx hy
    obtain ⟨Q,m,a,b⟩ := edges x (all.symm ▸ mem_univ x) y (all.symm ▸ mem_univ y) e
    obtain ⟨R,j,keep⟩ := copy_bags U ∅ m
    rw [union_empty] at keep
    exact ⟨R,j,keep (mem_inter.mpr ⟨a,hx⟩),keep (mem_inter.mpr ⟨b,hy⟩)⟩
  rw [copy_bag,inter_empty,union_empty]
  exact fun _ h => mem_inter.mpr ⟨root (mem_inter.mp h).1,(mem_inter.mp h).2⟩

theorem project_from_bag (link : g.Linked) (all : g.names = univ) (edges : g.Covers G)
    (small : Small k g) (m : W ∈ g.bags) (sub : P ⊆ W) (U : Area n) :
    ∃ t : GuideTree n, t.Linked ∧ t.names = U ∧ t.Covers G ∧ Small k t ∧
      P ∩ U ⊆ t.bag := by
  obtain ⟨a,b,_,l,names,c,bags,_⟩ := reroot link all edges m
  refine project_leaf l names c ?_ sub U
  intro B h
  rw [GuideTree.bags,bags] at h
  rcases mem_insert.mp h with rfl | j
  · exact small _ m
  rcases mem_union.mp j with i | i
  · exact small _ i
  rw [mem_singleton.mp i,card_empty]
  exact Nat.zero_le _

end HasseJump.Frontier.Detour.Leaf
