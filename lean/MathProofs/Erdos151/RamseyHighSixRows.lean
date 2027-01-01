import MathProofs.Erdos151.RamseyHighSixMass

/-! If all six rows are full, removing just one vertex never
suffices to fit the remaining labels into two partitions. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

structure Full (A : SimpleGraph Point) (L : Point → Label) : Prop extends HighSix.Profile A L where
  sum_eq : (∑ z, (L z).card) = 48

namespace Full

theorem escape (p : Full A L) (k : K.card = 3) (j : J.card = 3) (x : Point) :
    ∃ z ≠ x, ¬ OnSide (L z) K ∧ ¬ OnSide (L z) J := by
  by_contra none
  have side (z) (i : z ∈ univ \ {x}) : OnSide (L z) K ∨ OnSide (L z) J := by
    by_cases yes : OnSide (L z) K
    · exact .inl yes
    right
    by_contra no
    exact none ⟨z,fun e => (mem_sdiff.mp i).2 (mem_singleton.mpr e),yes,no⟩
  have cap := two_partitions_on p.rows side k j
  have eq := sum_sdiff (f := fun z => (L z).card) (subset_univ {x})
  rw [sum_singleton,p.sum_eq] at eq
  have := p.small x
  omega

def fit (L : Point → Label) (K : Label) := (twice L).filter fun z => OnSide (L z) K

theorem fit_cost (p : HighSix.Profile A L) (k : K.card = 3) :
    (∑ z, (L z).card) + 3*(block L K).card + 2*(fit L K).card ≤ 70 := by
  let T := triples L \ block L K
  let D := twice L \ fit L K
  have three (v) (i : v ∈ T) := mem_triple.mp (mem_sdiff.mp i).1
  have two (v) (i : v ∈ D) := mem_two.mp (mem_sdiff.mp i).1
  have dis : Disjoint T D := disjoint_left.mpr fun v i j => by
    have := three v i
    have := two v j
    omega
  have side (z) (out : z ∉ T ∪ D) : OnSide (L z) K := by
    by_cases low : (L z).card ≤ 1
    · exact side_small K low
    by_cases d : (L z).card = 2
    · by_contra no
      exact out (mem_union_right _ (mem_sdiff.mpr ⟨mem_two.mpr d,
        fun i => no (mem_filter.mp i).2⟩))
    have t : z ∈ triples L := mem_triple.mpr (by have := p.small z; omega)
    exact side_of_block (by
      by_contra no
      exact out (mem_union_left _ (mem_sdiff.mpr ⟨t,no⟩)))
  have bound := one_partition p.rows k _ side
  rw [sum_union dis,sum_congr rfl three,sum_congr rfl two,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at bound
  have t : T.card + (block L K).card = 6 := (card_sdiff_add_card_eq_card (block_sub k)).trans p.six
  have d : D.card + (fit L K).card = 8 :=
    (card_sdiff_add_card_eq_card (filter_subset _ _)).trans p.eight
  omega

theorem fit_bound (p : Full A L) (k : K.card = 3) :
    3*(block L K).card + 2*(fit L K).card ≤ 22 := by
  have := fit_cost p.toProfile k
  rw [p.sum_eq] at this
  omega

theorem hit_fit (p : Full A L) (i : x ∈ block L K) :
    neighborsIn A (twice L) x ⊆ fit L K := by
  intro z m
  exact mem_filter.mpr ⟨(mem_neighbors.mp m).1,side_opposite p.rows (mem_neighbors.mp m).2.symm i⟩

theorem pair_bound (p : Full A L) (few : mass A (triples L) ≤ 6)
    (k : K.card = 3) (j : J.card = 3) :
    (block L K ∪ block L J).card ≤ 4 := by
  let B := block L K ∪ block L J
  have sub : B ⊆ triples L := union_subset (block_sub k) (block_sub j)
  by_contra! large
  have sm : (triples L \ B).card ≤ 1 := by
    rw [card_sdiff_of_subset sub,p.six]
    change 4 < B.card at large
    omega
  obtain ⟨x,hx⟩ : ∃ x : Point, triples L \ B ⊆ {x} := by
    by_cases pos : (triples L \ B).Nonempty
    · obtain ⟨x,i⟩ := pos
      exact ⟨x,fun _ m => mem_singleton.mpr (card_le_one_iff.mp sm m i)⟩
    exact ⟨0,by rw [not_nonempty_iff_eq_empty.mp pos]; exact empty_subset _⟩
  obtain ⟨z,ne,left,right⟩ := p.escape k j x
  have outside (w) (i : w ∈ triples L) (no : w ∉ B) : w = x :=
    mem_singleton.mp (hx (mem_sdiff.mpr ⟨i,no⟩))
  have d : z ∈ twice L := by
    have lo : 1 < (L z).card := lt_of_not_ge (fun m => left (side_small _ m))
    have no : z ∉ B := fun i => (mem_union.mp i).elim
      (fun u => left (side_of_block u)) (fun u => right (side_of_block u))
    exact mem_two.mpr (by
      have := p.small z
      by_contra bad
      exact ne (outside z (mem_triple.mpr (by omega)) no))
  have inc : neighborsIn A (triples L) z ⊆ triples L \ B := by
    intro w m
    obtain ⟨i,e⟩ := mem_neighbors.mp m
    exact mem_sdiff.mpr ⟨i,fun u => (mem_union.mp u).elim
      (fun v => left (side_opposite p.rows e v)) (fun v => right (side_opposite p.rows e v))⟩
  have := card_le_card inc
  have := p.toProfile.two_hits few d
  omega

end Full

end Erdos151.MarkSums.HighSix
