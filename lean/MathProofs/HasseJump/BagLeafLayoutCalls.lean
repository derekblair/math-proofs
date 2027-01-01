import MathProofs.HasseJump.BagLeafLayoutGlue
import MathProofs.HasseJump.BagLeafLayoutResult

/-! # Counting all nodes of an eligible split tree

Charge an ordered missing pair to the component of its first vertex
unless that vertex is in the separator, in which case use the second.
A child inherits only pairs charged to it. At least one charged pair
goes missing from the child's account, paying for the child itself.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset Select

variable {n : ℕ} {H : Fin n → Fin n → Bool} {U X E C : Area n}

def omissions (H : Fin n → Fin n → Bool) (U : Area n) :=
  (U ×ˢ U).filter fun p => p.1 ≠ p.2 ∧ H p.1 p.2 ≠ true

def owner (X : Area n) (p : Fin n × Fin n) := if p.1 ∈ X then p.2 else p.1

def account (H : Fin n → Fin n → Bool) (U X C : Area n) :=
  (omissions H U).filter fun p => owner X p ∈ C

theorem inherited (sub : X ⊆ U) (inside : C ⊆ U) :
    omissions (saturate H X) (X ∪ C) ⊆ account H U X C := by
  intro p mp
  obtain ⟨both,ne,no⟩ := mem_filter.mp mp
  obtain ⟨i,j⟩ := mem_product.mp both
  have part := union_subset sub inside
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨part i,part j⟩,
    ne,fun h => no (saturate_iff.mpr (.inl h))⟩,?_⟩
  unfold owner
  split
  · rename_i m
    exact (mem_union.mp j).resolve_left (fun b => no (saturate_iff.mpr (.inr ⟨m,b,ne⟩)))
  rename_i m
  exact (mem_union.mp i).resolve_left m

theorem Eligible.charge (h : Eligible H U X E) (sym : ∀ i j, H i j = H j i)
    (part : C ∈ residualParts H U X) :
    (omissions (saturate H X) (X ∪ C)).card + 1 ≤ (account H U X C).card := by
  obtain ⟨i,mi,rfl⟩ := mem_image.mp part
  have small := h.shrinks sym mi
  have missing : ¬ U ⊆ retain H U X i := fun sub => small.not_ge (card_le_card sub)
  obtain ⟨j,mj,out⟩ := not_subset.mp missing
  have off : j ∉ X := fun m => out (mem_union_left _ m)
  have free := (mem_sdiff.mp mi).2
  have seen : i ∈ liveSide H (U \ X) i := (mem_liveSide mi).mpr ⟨mi,.inl rfl⟩
  have no : H i j ≠ true := fun e => out (mem_union_right _
    ((mem_liveSide mi).mpr ⟨mem_sdiff.mpr ⟨mj,off⟩,.inr (.edge e)⟩))
  have ne : i ≠ j := fun eq => out (mem_union_right _ (eq ▸ seen))
  have pair : (i,j) ∈ account H U X (liveSide H (U \ X) i) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_sdiff.mp mi).1,mj⟩,ne,no⟩,?_⟩
    simpa only [owner,ite_eq_right free] using seen
  refine card_lt_card ⟨inherited h.sub (fun _ m => (mem_sdiff.mp
    ((mem_liveSide mi).mp m).1).1),fun back => ?_⟩
  exact out (mem_product.mp (mem_filter.mp (back pair)).1).2

theorem Eligible.budget (h : Eligible H U X E) (sym : ∀ i j, H i j = H j i) :
    (∑ C ∈ residualParts H U X, ((omissions (saturate H X) (X ∪ C)).card + 1)) ≤
      (omissions H U).card := by
  have apart : (↑(residualParts H U X) : Set (Area n)).PairwiseDisjoint (account H U X) := by
    intro C mc D md ne
    obtain ⟨i,mi,ei⟩ := mem_image.mp mc
    obtain ⟨j,mj,ej⟩ := mem_image.mp md
    have sep : Disjoint C D := by
      rw [← ei,← ej]
      exact live_apart sym mi mj (fun eq => ne (ei.symm.trans (eq.trans ej)))
    exact disjoint_left.mpr fun _ a b =>
      disjoint_left.mp sep (mem_filter.mp a).2 (mem_filter.mp b).2
  refine (sum_le_sum (fun C m => h.charge sym m)).trans ?_
  rw [← card_biUnion apart]
  apply card_le_card
  intro _ m
  obtain ⟨_,_,p⟩ := mem_biUnion.mp m
  exact (mem_filter.mp p).1

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
