import MathProofs.Erdos151.RamseyCrossedMarks

/-! In the crossed case every vertex of the large block needs
two neighbors there. An exterior vertex seeing two of the four
would be a third common neighbor of vertices of degree at most six. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x a b : Point}

variable {B : Finset Point} {r s : Fin 6}

theorem four_exterior (h : Thin A univ 8) (size : B.card = 4)
    (low : ∀ z ∈ B, (neighborsIn A univ z).card ≤ 6)
    (inside : ∀ z ∈ B, 2 ≤ (neighborsIn A B z).card) (out : x ∉ B) :
    (neighborsIn A B x).card ≤ 1 := by
  by_contra! many
  obtain ⟨u,i,v,j,ne⟩ := one_lt_card.mp many
  obtain ⟨a,e⟩ := mem_neighbors.mp i
  obtain ⟨b,f⟩ := mem_neighbors.mp j
  have no := h.tf (mem_univ x) (mem_univ u) (mem_univ v) e f
  have sub : neighborsIn A B u ∪ neighborsIn A B v ⊆ B \ {u,v} := by
    intro y m
    have n := (union_subset (show neighborsIn A B u ⊆ B from filter_subset _ _)
      (show neighborsIn A B v ⊆ B from filter_subset _ _)) m
    refine mem_sdiff.mpr ⟨n,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl) <;> rcases mem_union.mp m with t|t
    · exact (mem_neighbors.mp t).2.ne rfl
    · exact no (mem_neighbors.mp t).2.symm
    · exact no (mem_neighbors.mp t).2
    · exact (mem_neighbors.mp t).2.ne rfl
  have pair : ({u,v} : Finset Point) ⊆ B := insert_subset a (singleton_subset_iff.mpr b)
  have bound := card_le_card sub
  rw [card_sdiff_of_subset pair,size,card_pair_eq_two_iff.mpr ne] at bound
  let S := neighborsIn A B u ∩ neighborsIn A B v
  have cnt : 2 ≤ S.card := by
    have := inside u a
    have := inside v b
    have := card_union_add_card_inter (neighborsIn A B u) (neighborsIn A B v)
    unfold S
    omega
  have absent : x ∉ S := fun m => out (mem_neighbors.mp (mem_inter.mp m).1).1
  have inc : insert x S ⊆ label A univ u v := by
    intro y m
    rcases mem_insert.mp m with rfl|t
    · exact mem_label.mpr ⟨mem_univ _,e.symm,f.symm⟩
    obtain ⟨l,k⟩ := mem_inter.mp t
    exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp l).2,(mem_neighbors.mp k).2⟩
  have cap := card_le_card inc
  rw [card_insert_of_notMem absent] at cap
  have := LowPairs.common h ne (low u a) (low v b) (by omega)
  omega

theorem MissedPair.square (p : MissedPair A L x a b)
    (same : ∀ d ∈ twice L, d ≠ x → L d = {r,s})
    (cross : ¬ OnSide {r,s} (L b)) (z) (m : z ∈ block L (L b)) :
    2 ≤ (neighborsIn A (block L (L b)) z).card := by
  have empty : neighborsIn A (twice L) z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d i
    obtain ⟨u,e⟩ := mem_neighbors.mp i
    have side := side_opposite p.data.rows e.symm m
    by_cases eq : d = x
    · rw [eq] at side
      exact p.across (.inr side)
    rw [same d u eq] at side
    exact cross side
  have k := mem_triple.mp p.second.mem
  have sub : neighborsIn A (triples L) z ⊆ neighborsIn A (block L (L b)) z := by
    intro w i
    obtain ⟨t,e⟩ := mem_neighbors.mp i
    exact mem_neighbors.mpr ⟨on_block k t (side_opposite p.data.rows e.symm m),e⟩
  have need := p.data.need z
  rw [empty,card_empty,mem_triple.mp (block_sub k m)] at need
  have := card_le_card sub
  omega

end Erdos151.MarkSums.TripleBlocks
