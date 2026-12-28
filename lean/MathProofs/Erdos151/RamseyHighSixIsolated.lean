import MathProofs.Erdos151.RamseyHighSixRemainder

/-! Two isolated ends would need nine different doubles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Full
private theorem meet_cell {U V H F G : Label} (v : V.card = 3)
    (common : 2 ≤ (V ∩ U).card) (cell : (U ∩ H).card ≤ 1)
    (f : F.card = 2) (inside : F ⊆ H) (second : F ⊆ V)
    (first : G ⊆ U) (crossing : ¬ G ⊆ other H) : ¬ Disjoint G F := by
  obtain ⟨a,i,j⟩ := not_subset.mp crossing
  have m : a ∈ U ∩ H := mem_inter.mpr ⟨first i,by simpa using j⟩
  have cap := card_le_card (union_subset second (show V ∩ U ⊆ V from inter_subset_left))
  have := card_union_add_card_inter F (V ∩ U)
  obtain ⟨b,n⟩ := card_pos.mp (show 0 < (F ∩ (V ∩ U)).card by omega)
  obtain ⟨u,w⟩ := mem_inter.mp n
  have eq := card_le_one_iff.mp cell m (mem_inter.mpr ⟨(mem_inter.mp w).2,inside u⟩)
  exact fun dis => disjoint_left.mp dis i (by rw [eq]; exact u)

set_option maxHeartbeats 800000 in
theorem isolated (p : Full A L) (k : K.card = 3) (a : 2 ≤ (pool L K).card)
    (b : 2 ≤ (pool L (other K)).card) (rest : triples L \ block L K = {x,y})
    (ne : x ≠ y) (no : ¬ A.Adj x y) : False := by
  let B := neighborsIn A (twice L) x
  let C := neighborsIn A (twice L) y
  have i : x ∈ triples L := (mem_sdiff.mp (show x ∈ triples L \ block L K by rw [rest]; simp)).1
  have j : y ∈ triples L := (mem_sdiff.mp (show y ∈ triples L \ block L K by rw [rest]; simp)).1
  have l : 5 ≤ B.card := (end_need p.toProfile k rest).2 no
  have r : 5 ≤ C.card := (end_need p.toProfile k (rest.trans (pair_comm _ _))).2 (fun e => no e.symm)
  have sub : B ∪ C ⊆ twice L := union_subset (filter_subset _ _) (filter_subset _ _)
  have bound : (B ∩ C).card ≤ 2 := by
    have h := joint p.toProfile i j ne
    exact (Nat.le_add_left _ _).trans h
  have := card_union_add_card_inter B C
  have := card_le_card sub
  have := p.eight
  have cover := eq_of_subset_of_card_le sub (by omega)
  let U := other (L x)
  let V := other (L y)
  have common : 2 ≤ (V ∩ U).card := by
    obtain ⟨w,m⟩ := card_pos.mp (show 0 < (B ∩ C).card by omega)
    obtain ⟨h,g⟩ := mem_inter.mp m
    have inc : L w ⊆ V ∩ U := fun _ t => mem_inter.mpr
      ⟨near_triple p.rows (mem_neighbors.mp g).2 t,near_triple p.rows (mem_neighbors.mp h).2 t⟩
    exact (mem_two.mp (mem_neighbors.mp h).1).symm.le.trans (card_le_card inc)
  obtain ⟨z,d,miss,out,two⟩ := p.off_rest k rest j
  have u : L z ⊆ U := by
    rw [← cover] at d
    have m := (mem_union.mp d).resolve_right (fun n => out (.inr (near_triple p.rows (mem_neighbors.mp n).2)))
    exact near_triple p.rows (mem_neighbors.mp m).2
  obtain ⟨H,cell,many,crossing⟩ :
      ∃ H : Label, (U ∩ H).card ≤ 1 ∧ 2 ≤ (pool L H).card ∧ ¬ L z ⊆ other H := by
    by_cases h : (U ∩ K).card ≤ 1
    · exact ⟨K,h,a,fun s => miss (.inr s)⟩
    have size : U.card = 3 := other_three (mem_triple.mp i)
    have := cell_partition U K
    exact ⟨other K,by omega,b,by rw [other_other]; exact fun s => miss (.inl s)⟩
  have away (w) (m : w ∈ pool L H) : w ∉ B := by
    intro n
    have inc : L w ⊆ U ∩ H := fun _ t => mem_inter.mpr
      ⟨near_triple p.rows (mem_neighbors.mp n).2 t,(mem_filter.mp m).2 t⟩
    have := card_le_card inc
    have := mem_two.mp (mem_filter.mp m).1
    omega
  let N := neighborsIn A (twice L) z
  have sep : Disjoint B N := by
    apply disjoint_left.mpr
    intro w m n
    have inc := union_subset (show L z ⊆ U from u) (near_triple p.rows (mem_neighbors.mp m).2)
    have cap := card_le_card inc
    rw [card_union_of_disjoint (p.rows.apart _ _ (mem_neighbors.mp n).2),mem_two.mp d,
      mem_two.mp (mem_neighbors.mp m).1,show U.card = 3 from other_three (mem_triple.mp i)] at cap
    omega
  have dis : Disjoint (pool L H) (B ∪ N) := by
    apply disjoint_left.mpr
    intro w m n
    obtain ⟨t,h⟩ := mem_filter.mp m
    have e := (mem_neighbors.mp ((mem_union.mp n).resolve_left (away w m))).2
    rw [← cover] at t
    have v := (mem_union.mp t).resolve_left (away w m)
    exact meet_cell (other_three (mem_triple.mp j)) common cell (mem_two.mp (mem_filter.mp m).1)
      h (near_triple p.rows (mem_neighbors.mp v).2) u crossing (p.rows.apart _ _ e)
  have cap := card_le_card (show pool L H ∪ (B ∪ N) ⊆ twice L from
    union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _)))
  rw [card_union_of_disjoint dis,card_union_of_disjoint sep,p.eight] at cap
  change 2 ≤ N.card at two
  omega

end Full

end Erdos151.MarkSums.HighSix
