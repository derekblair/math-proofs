import MathProofs.HasseJump.BagLeafAdhesionSplice
import MathProofs.HasseJump.BagLeafCompare

/-! # Inserting a hidden piece at a retained bag

The first host search may stop above the proposed position. If it
does, every required contact is still present. Descending through
an old graft is safe because its left child contains the retained
tree, and hence still contains the proposed position.
-/

namespace HasseJump.Frontier.Detour.Leaf.Mark
open Finset Guide

variable {n k : ℕ} {A B : Area n} {g h z : GuideTree n}

theorem insert_piece (d : Grafts A k g z) (link : z.Linked) (host : B ∈ g.bags)
    (sm : Small k h) (mask : h.names ∩ A ⊆ B) : Grafts A k g (spliceAt B h z) := by
  induction d with
  | tip W =>
    have eq : B = W := mem_singleton.mp host
    exact .hide (.tip W) sm (mask.trans eq.le)
  | @fork W a b l r dl dr il ir =>
    rw [spliceAt]
    by_cases top : B ⊆ W
    · rw [ite_eq_left top]
      exact .hide (.fork dl dr) sm (mask.trans top)
    rw [ite_eq_right top]
    have inside := (mem_insert.mp host).resolve_left (fun e => top e.le)
    by_cases left : ∃ X ∈ l.bags, B ⊆ X
    · rw [ite_eq_left left]
      refine .fork (il link.1 ?_) dr
      rcases mem_union.mp inside with yes | other
      · exact yes
      obtain ⟨X,m,sub⟩ := left
      exact (top ((subset_inter (sub.trans (GuideTree.subset_names_of_bag m))
        (GuideTree.subset_names_of_bag (dr.subset other))).trans link.2.2.2.2)).elim
    rw [ite_eq_right left]
    exact .fork dl (ir link.2.1 ((mem_union.mp inside).resolve_left fun i =>
      left ⟨B,dl.subset i,subset_rfl⟩))
  | @hide b t w base sw off ih =>
    rw [spliceAt]
    by_cases top : B ⊆ t.bag
    · rw [ite_eq_left top]
      exact .hide (.hide base sw off) sm (mask.trans top)
    rw [ite_eq_right top,ite_eq_left (show ∃ X ∈ t.bags, B ⊆ X from
      ⟨B,base.subset host,subset_rfl⟩)]
    have same := (ih link.1 host).root.trans base.root.symm
    have full := Grafts.hide (ih link.1 host) sw (off.trans same.symm.le)
    rwa [same] at full

end HasseJump.Frontier.Detour.Leaf.Mark
