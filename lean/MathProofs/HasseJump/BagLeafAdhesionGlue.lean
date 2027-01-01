import MathProofs.HasseJump.BagLeafAdhesion

/-! # Replacing a fork by a local tree

The two adhesions may need different hosts in that tree. Attaching
the first child keeps all original bags, and every name it shares with
the second child already belongs to the old fork. Hence the second
splice uses the same adhesion it would have used in isolation.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {P B : Area n}
  {l r t a b : GuideTree n}

def glueAt (B : Area n) (l r t a b : GuideTree n) : GuideTree n :=
  spliceAt (B ∩ r.bag) b (spliceAt (B ∩ l.bag) a t)

theorem LocalPiece.host (piece : LocalPiece G k B P t)
    (cl : CliqueAdhesions G l B) : ∃ Q ∈ t.bags, B ∩ l.bag ⊆ Q :=
  adhesion_host piece.linked piece.covers
    (by rw [piece.names]; exact inter_subset_left) (cl _ (incoming_mem l B))

theorem Glued.fork (link : (GuideTree.fork B l r).Linked)
    (cl : CliqueAdhesions G (.fork B l r) P) (piece : LocalPiece G k B P t)
    (left : Glued G k l B a) (right : Glued G k r B b) :
    Glued G k (.fork B l r) P (glueAt B l r t a b) := by
  obtain ⟨_,_,ul,ur,meet⟩ := link
  have share : t.names ∩ a.names ⊆ B ∩ l.bag := by
    rw [piece.names,left.names]
    exact fun _ m => mem_inter.mpr ⟨(mem_inter.mp m).1,ul m⟩
  have first := spliceAt_spec piece.linked left.linked share left.up (piece.host cl.left)
  have share' : (spliceAt (B ∩ l.bag) a t).names ∩ b.names ⊆ B ∩ r.bag := by
    rw [first.names,piece.names,left.names,right.names]
    intro x m
    obtain ⟨i,j⟩ := mem_inter.mp m
    have z : x ∈ B := (mem_union.mp i).elim id (fun h => meet (mem_inter.mpr ⟨h,j⟩))
    exact mem_inter.mpr ⟨z,ur (mem_inter.mpr ⟨z,j⟩)⟩
  obtain ⟨Q,q,sub⟩ := piece.host cl.right
  have second := spliceAt_spec first.linked right.linked share' right.up
    ⟨Q,by rw [first.bags]; exact mem_union_left _ q,sub⟩
  have all : (glueAt B l r t a b).bags = (t.bags ∪ a.bags) ∪ b.bags := by
    rw [glueAt,second.bags,first.bags]
  refine ⟨second.linked,?_,?_,?_,?_⟩
  · rw [glueAt,second.names,first.names,piece.names,left.names,right.names,
      GuideTree.names,union_assoc]
  · intro W m
    rw [all] at m
    rcases mem_union.mp m with i | j
    · exact (mem_union.mp i).elim (piece.small W) (left.small W)
    exact right.small W j
  · rw [glueAt,second.root,first.root]
    exact piece.up
  intro W m x hx y hy e
  rw [all]
  rcases mem_insert.mp m with rfl | h
  · obtain ⟨R,i,pair⟩ := piece.covers x (piece.names.symm ▸ hx) y
      (piece.names.symm ▸ hy) e
    exact ⟨R,mem_union_left _ (mem_union_left _ i),pair⟩
  rcases mem_union.mp h with j | j
  · obtain ⟨R,i,pair⟩ := left.preserves W j x hx y hy e
    exact ⟨R,mem_union_left _ (mem_union_right _ i),pair⟩
  obtain ⟨R,i,pair⟩ := right.preserves W j x hx y hy e
  exact ⟨R,mem_union_right _ i,pair⟩

end HasseJump.Frontier.Detour.Leaf
