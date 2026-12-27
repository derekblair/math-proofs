import MathProofs.Erdos151.RamseySevenSideCover

/-! If every positive vertex meets the seven triples, there must be
three populated blocks. A vertex of triple degree two accounts for
the unique block of size three. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

structure SplitSeven (A : SimpleGraph Point) (L : Point → Label) : Prop where
  rows : Rows A L
  size : (triples L).card = 7
  hit : ∀ z, 2 ≤ (L z).card → (neighborsIn A (triples L) z).Nonempty
  cap : ∀ a ∈ triples L, (block L (L a)).card ≤ 3
  apart : ∀ a ∈ triples L, ∀ b ∈ triples L, b ∉ block L (L a) →
    (block L (L a)).card + (block L (L b)).card ≤ 5

theorem block_degree (h : Rows A L) (i : x ∈ triples L) :
    (neighborsIn A (triples L) x).card + 1 ≤ (block L (L x)).card := by
  rw [block_size]
  have a : x ∈ cls L (L x) := mem_cls.mpr rfl
  have := card_pos.mpr (show (cls L (L x)).Nonempty from ⟨x,a⟩)
  have := card_le_card (opposite_class h (mem_triple.mp i) a)
  omega

set_option synthInstance.maxSize 2048 in
theorem split_seven {X : Point → Finset Point}
    (ok : layerTest 9 6 30 118 134 X L false = true) (r : ResidualGraph 118 134 X)
    (size : (triples L).card = 7) (floor : 39 ≤ ∑ x, (L x).card)
    (hit : ∀ z, 2 ≤ (L z).card → (neighborsIn r.graph (triples L) z).Nonempty) :
    SplitSeven r.graph L := by
  have h := of_layer r ok
  have two (a) (i : a ∈ triples L) : 2 ≤ (block L (L a)).card := by
    have := card_pos.mpr (hit a (by have := mem_triple.mp i; omega))
    have := block_degree h i
    omega
  have apart (a) (i : a ∈ triples L) (b) (j : b ∈ triples L) (out : b ∉ block L (L a)) :
      (block L (L a)).card + (block L (L b)).card ≤ 5 := by
    have dis := block_disjoint out
    have sub := union_subset (block_sub (L := L) (mem_triple.mp i))
      (block_sub (L := L) (mem_triple.mp j))
    have missed : ¬ triples L ⊆ block L (L a) ∪ block L (L b) := by
      intro inc
      have full := Subset.antisymm sub inc
      exact seven_cover ok size i j out full (side_cover h full hit)
    obtain ⟨c,m,no⟩ := not_subset.mp missed
    have sep := disjoint_union_left.mpr
      ⟨block_disjoint (fun u => no (mem_union_left _ u) : c ∉ block L (L a)),
       block_disjoint (fun u => no (mem_union_right _ u) : c ∉ block L (L b))⟩
    have all := card_le_card (union_subset sub (block_sub (mem_triple.mp m)))
    rw [card_union_of_disjoint sep,card_union_of_disjoint dis] at all
    have := two c m
    omega
  refine ⟨h,size,hit,?_,apart⟩
  intro a i
  have k := mem_triple.mp i
  have missed : ¬ triples L ⊆ block L (L a) := by
    intro inc
    have full : block L (L a) ∪ block L (L a) = triples L := by
      rw [union_idempotent]
      exact Subset.antisymm (block_sub k) inc
    have side := side_cover h full hit
    have := side_sum_le h k univ (fun z _ => (side z).elim id id)
    omega
  obtain ⟨b,j,out⟩ := not_subset.mp missed
  have := apart a i b j out
  have := two b j
  omega

end Erdos151.MarkSums.TripleBlocks
