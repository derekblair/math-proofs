import MathProofs.Erdos151.RamseySixApartEndsPool

/-! The three doubles seeing x but missing y share a pair with two copies
of the opposite triple. One mark of the pair also belongs to y.
Omitting x leaves that row intact but limits it to seven entries. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks Full

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point} {K : Label}

namespace Tight

private theorem apart_short (p : Tight A L) (k : K.card = 3)
    (rest : triples L \ block L K = {x,y})
    (cover : neighborsIn A (twice L) x ∪ neighborsIn A (twice L) y = twice L)
    (placed : ∀ z ∈ neighborsIn A (twice L) x \ neighborsIn A (twice L) y, L z ⊆ other K)
    (j : (L y).card = 3) (large : 2 ≤ (other K ∩ L y).card)
    {a : Fin 6} (ax : a ∈ other (L x)) (ay : a ∈ other K ∩ L y) : (row L a).card ≤ 7 := by
  let S : Finset Point := univ \ {x}
  have sides (z) (m : z ∈ S) : OnSide (L z) (other K) ∨ OnSide (L z) (L y) := by
    by_cases one : (L z).card ≤ 1
    · exact .inl (side_small _ one)
    by_cases d : z ∈ twice L
    · rw [← cover] at d
      by_cases hit : z ∈ neighborsIn A (twice L) y
      · exact .inr (.inr (near_triple p.rows (mem_neighbors.mp hit).2))
      exact .inl (.inl (placed z (mem_sdiff.mpr ⟨(mem_union.mp d).resolve_right hit,hit⟩)))
    have t : z ∈ triples L := mem_triple.mpr (by rw [mem_two] at d; have := p.small z; omega)
    by_cases inside : z ∈ block L K
    · exact .inl (side_of_block inside).flip
    have pair : z ∈ triples L \ block L K := mem_sdiff.mpr ⟨t,inside⟩
    rw [rest] at pair
    have ne : z ≠ x := fun e => (mem_sdiff.mp m).2 (mem_singleton.mpr e)
    have eq := mem_singleton.mp ((mem_insert.mp pair).resolve_left ne)
    rw [eq]
    exact .inr (.inl (Subset.refl _))
  have cap := cell_row_on p.rows (other_three k) j sides a ay
  have sub : row L a ⊆ S.filter fun z => a ∈ L z := by
    intro z m
    have h : a ∈ L z := (mem_filter.mp m).2
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,h⟩
    intro u
    rw [mem_singleton.mp u] at h
    exact mem_other.mp ax h
  have := card_le_card sub
  omega

set_option maxHeartbeats 800000 in
theorem apart_row (p : Tight A L) (k : K.card = 3) (right : (cls L (other K)).card = 2)
    (rest : triples L \ block L K = {x,y})
    (small : (other (L x) ∩ K).card ≤ 1) (big : 2 ≤ (other (L y) ∩ K).card)
    (cover : neighborsIn A (twice L) x ∪ neighborsIn A (twice L) y = twice L)
    (three : 3 ≤ (neighborsIn A (twice L) x \ neighborsIn A (twice L) y).card)
    (placed : ∀ z ∈ neighborsIn A (twice L) x \ neighborsIn A (twice L) y, L z ⊆ other K) :
    False := by
  let D := neighborsIn A (twice L) x \ neighborsIn A (twice L) y
  let P := other (L x) ∩ other K
  have i : x ∈ triples L \ block L K := by rw [rest]; simp
  have j : (L y).card = 3 :=
    mem_triple.mp (mem_sdiff.mp (show y ∈ triples L \ block L K by rw [rest]; simp)).1
  have two : P.card = 2 := by
    obtain ⟨u,m,n⟩ := not_subset.mp (show ¬ L x ⊆ K from fun s => outside_side k i (.inl s))
    have pos := card_pos.mpr (show (other K ∩ L x).Nonempty from
      ⟨u,mem_inter.mpr ⟨mem_other.mpr n,m⟩⟩)
    have t := cell_partition (other K) (L x)
    rw [inter_comm (other K) (other (L x))] at t
    have := cell_partition (other (L x)) K
    have := other_three (mem_triple.mp (mem_sdiff.mp i).1)
    have := other_three k
    unfold P
    omega
  have large : 2 ≤ (other K ∩ L y).card := by
    have t := cell_partition (other (L y)) K
    rw [inter_comm (other (L y)) (other K)] at t
    have := cell_partition (other K) (L y)
    have := other_three j
    have := other_three k
    omega
  have meet := card_le_card (union_subset (show P ⊆ other K from inter_subset_right)
    (show other K ∩ L y ⊆ other K from inter_subset_left))
  have := card_union_add_card_inter P (other K ∩ L y)
  have := other_three k
  obtain ⟨a,h⟩ := card_pos.mp (show 0 < (P ∩ (other K ∩ L y)).card by omega)
  obtain ⟨am,ay⟩ := mem_inter.mp h
  obtain ⟨b,bm,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Label).card < P.card by rw [card_singleton,two]; decide)
  have ne : a ≠ b := fun eq => out (mem_singleton.mpr eq.symm)
  have dis : Disjoint (cls L (other K)) D := by
    apply disjoint_left.mpr
    intro z u v
    have d := mem_two.mp (mem_neighbors.mp (mem_sdiff.mp v).1).1
    rw [mem_cls.mp u,other_three k] at d
    omega
  have sub : cls L (other K) ∪ D ⊆ row L a ∩ row L b := by
    intro z m
    have inc : P ⊆ L z := by
      rcases mem_union.mp m with u|u
      · rw [mem_cls.mp u]; exact inter_subset_right
      obtain ⟨d,e⟩ := mem_neighbors.mp (mem_sdiff.mp u).1
      have label : L z ⊆ P := apart_inter (near_triple p.rows e) (placed z u)
      exact (eq_of_subset_of_card_le label (by rw [two,mem_two.mp d])).symm.subset
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,inc am⟩,mem_filter.mpr ⟨mem_univ _,inc bm⟩⟩
  have count := card_le_card sub
  rw [card_union_of_disjoint dis,right] at count
  change 3 ≤ D.card at three
  have := (p.shared a b ne (by omega)).2
  have := p.apart_short k rest cover placed j large (mem_inter.mp am).1 ay
  omega

end Tight

end Erdos151.MarkSums.HighSix
