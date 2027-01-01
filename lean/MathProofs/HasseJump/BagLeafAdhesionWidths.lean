import MathProofs.HasseJump.BagLeafAdhesionGlue
import MathProofs.HasseJump.BagLeafGuideProject
import MathProofs.HasseJump.BagCompletion
import MathProofs.HasseJump.BagSelectFromSchedule

/-! # The maximum of the local widths

After completing each adhesion it suffices to bound the width of each
induced graph separately. No compatibility of the local decompositions
is assumed. Retaining isolated names outside a bag lets the local
width statements use the original vertex type.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U P : Area n} {d : GuideTree n}

def LocalWidths (G : Fin n → Fin n → Bool) (k : ℕ) (d : GuideTree n) : Prop :=
  ∀ U ∈ d.bags, TreewidthLE (fun x y => induced G U x y = true) k

theorem localWidths_of_width (w : TreewidthLE (fun x y => G x y = true) k) :
    LocalWidths G k d :=
  fun _ _ => Exact.Completion.restrictWidth (fun _ _ e => (induced_iff.mp e).2.2) w

theorem localPiece_of_width (w : TreewidthLE (fun x y => induced G U x y = true) k)
    (cl : ∀ a ∈ P ∩ U, ∀ b ∈ P ∩ U, a ≠ b → G a b = true) :
    ∃ t, LocalPiece G k U P t := by
  obtain ⟨g,l,all,c,s⟩ := Select.Fatness.from_treewidth (G := induced G U)
    (fun _ _ e => e) w
  have clique : ∀ a ∈ P ∩ U, ∀ b ∈ P ∩ U, a ≠ b → induced G U a b = true :=
    fun a ma b mb ne => induced_iff.mpr
      ⟨(mem_inter.mp ma).2,(mem_inter.mp mb).2,cl a ma b mb ne⟩
  obtain ⟨W,m,sub⟩ := adhesion_host l c (by rw [all]; exact subset_univ _) clique
  obtain ⟨t,lt,names,cov,small,up⟩ := project_from_bag l all c s m sub U
  refine ⟨t,lt,names,GuideTree.Covers.induced names.le cov,small,?_⟩
  exact fun _ h => up (mem_inter.mpr ⟨h,(mem_inter.mp h).2⟩)

theorem glue_local_widths (link : d.Linked) (cl : CliqueAdhesions G d P)
    (widths : LocalWidths G k d) : ∃ t, Glued G k d P t := by
  induction d generalizing P with
  | tip U =>
    obtain ⟨t,piece⟩ := localPiece_of_width (U := U) (P := P)
      (widths U (mem_singleton_self _)) (cl _ (incoming_mem (.tip U) P))
    exact ⟨t,piece.tip⟩
  | fork B l r il ir =>
    obtain ⟨t,piece⟩ := localPiece_of_width (U := B) (P := P)
      (widths B (mem_insert_self _ _)) (cl _ (incoming_mem (.fork B l r) P))
    obtain ⟨a,left⟩ := il link.1 cl.left
      (fun _ m => widths _ (mem_insert_of_mem (mem_union_left _ m)))
    obtain ⟨b,right⟩ := ir link.2.1 cl.right
      (fun _ m => widths _ (mem_insert_of_mem (mem_union_right _ m)))
    exact ⟨_,Glued.fork link cl piece left right⟩

theorem Glued.width {g : GuideTree n} (a : Glued G k d P g) (all : d.names = univ)
    (edges : d.Covers G) : TreewidthLE (fun x y => G x y = true) k := by
  obtain ⟨T,_⟩ := GuideTree.decomposition (R := fun x y => G x y = true)
    (fun _ _ e => e) a.linked (a.names.trans all) (a.covers edges) a.small
  exact ⟨T⟩

theorem width_iff_local (link : d.Linked) (all : d.names = univ) (edges : d.Covers G)
    (cl : CliqueAdhesions G d ∅) :
    TreewidthLE (fun x y => G x y = true) k ↔ LocalWidths G k d := by
  refine ⟨localWidths_of_width,fun w => ?_⟩
  obtain ⟨_,a⟩ := glue_local_widths link cl w
  exact a.width all edges

theorem fillAdhesions_width (link : d.Linked) (all : d.names = univ) (edges : d.Covers G) :
    TreewidthLE (fun x y => fillAdhesions G d x y = true) k ↔
      LocalWidths (fillAdhesions G d) k d :=
  width_iff_local link all (covers_fillAdhesions edges) complete_adhesions

end HasseJump.Frontier.Detour.Leaf
