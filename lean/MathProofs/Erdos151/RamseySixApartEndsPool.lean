import MathProofs.Erdos151.RamseySixShared

/-! Orient the block so the complement of the first isolated
label meets K in at most one mark. A double meeting only the
first isolated vertex must lie wholly on the opposite side. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks Full

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point} {K : Label}

namespace Tight

theorem apart_inter {S U V : Label} (u : S ⊆ U) (v : S ⊆ V) : S ⊆ U ∩ V :=
  fun _ m => mem_inter.mpr ⟨u m,v m⟩

set_option maxHeartbeats 800000 in
theorem apart_pool (p : Tight A L) (rest : triples L \ block L K = {x,y})
    (small : (other (L x) ∩ K).card ≤ 1) (many : 2 ≤ (pool L K).card)
    (five : 5 ≤ (neighborsIn A (twice L) x).card)
    (cover : neighborsIn A (twice L) x ∪ neighborsIn A (twice L) y = twice L)
    (common : 2 ≤ (other (L y) ∩ other (L x)).card) :
    2 ≤ (other (L y) ∩ K).card ∧
    ∀ z ∈ neighborsIn A (twice L) x \ neighborsIn A (twice L) y, L z ⊆ other K := by
  let B := neighborsIn A (twice L) x
  let C := neighborsIn A (twice L) y
  let U := other (L x)
  let V := other (L y)
  change 5 ≤ B.card at five
  change B ∪ C = twice L at cover
  change (U ∩ K).card ≤ 1 at small
  have j : y ∈ triples L := (mem_sdiff.mp (show y ∈ triples L \ block L K by rw [rest]; simp)).1
  have away (w) (m : w ∈ pool L K) : w ∉ B := by
    intro n
    have inc : L w ⊆ U ∩ K := apart_inter (near_triple p.rows (mem_neighbors.mp n).2)
      (mem_filter.mp m).2
    have := card_le_card inc
    have := mem_two.mp (mem_filter.mp m).1
    omega
  have second (w) (m : w ∈ pool L K) : L w ⊆ V := by
    have d := (mem_filter.mp m).1
    rw [← cover] at d
    exact near_triple p.rows (mem_neighbors.mp ((mem_union.mp d).resolve_left (away w m))).2
  constructor
  · obtain ⟨w,m⟩ := card_pos.mp (show 0 < (pool L K).card by omega)
    exact (mem_two.mp (mem_filter.mp m).1).symm.le.trans
      (card_le_card (apart_inter (second w m) (mem_filter.mp m).2))
  intro z m
  obtain ⟨b,c⟩ := mem_sdiff.mp m
  obtain ⟨d,e⟩ := mem_neighbors.mp b
  by_contra crossing
  have miss : ¬ OnSide (L z) K := fun s =>
    Or.elim s (fun inc => away z (mem_filter.mpr ⟨d,inc⟩) b) crossing
  have sub : neighborsIn A (triples L) z ⊆ {x} := by
    intro w n
    rcases mem_insert.mp (outside_neighbors p.toProfile miss rest n) with u|u
    · exact mem_singleton.mpr u
    have h : A.Adj z y := by rw [← mem_singleton.mp u]; exact (mem_neighbors.mp n).2
    exact (c (mem_neighbors.mpr ⟨d,h.symm⟩)).elim
  let N := neighborsIn A (twice L) z
  have two : 2 ≤ N.card := by
    have a := card_le_card sub
    rw [card_singleton] at a
    have t := p.need z
    rw [mem_two.mp d] at t
    change 2 ≤ (neighborsIn A (twice L) z).card
    omega
  have sep : Disjoint B N := by
    apply disjoint_left.mpr
    intro w r n
    exact p.rows.thin.tf (mem_univ x) (mem_univ z) (mem_univ w) e
      (mem_neighbors.mp r).2 (mem_neighbors.mp n).2
  have dis : Disjoint (pool L K) (B ∪ N) := by
    apply disjoint_left.mpr
    intro w r n
    have h := (mem_neighbors.mp ((mem_union.mp n).resolve_left (away w r))).2
    exact meet_cell (other_three (mem_triple.mp j)) common small
      (mem_two.mp (mem_filter.mp r).1) (mem_filter.mp r).2 (second w r)
      (near_triple p.rows e) crossing (p.rows.apart _ _ h)
  have cap := card_le_card (show pool L K ∪ (B ∪ N) ⊆ twice L from
    union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _)))
  rw [card_union_of_disjoint dis,card_union_of_disjoint sep,p.eight] at cap
  omega

end Tight

end Erdos151.MarkSums.HighSix
