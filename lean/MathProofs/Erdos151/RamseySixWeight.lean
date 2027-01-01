import MathProofs.Erdos151.RamseySixTripleLimit
import MathProofs.Erdos151.RamseySixDistinct

/-! Away from the quads the ordered weight is determined by the
triple mass and the edges meeting doubles. A single quad can add
at most six, since all its double neighbors have the same label. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks
open Frozen TripleBlocks Heavy

variable {A : SimpleGraph Point} {L : Point → Label}

theorem quad_limit (p : SixBudget A L) {x : Point} (i : x ∈ quads L) :
    (neighborsIn A (twice L) x).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro d f a b
  by_contra ne
  apply distinct p (mem_neighbors.mp a).1 (mem_neighbors.mp b).1 ne
  rw [quad_labels p.toRows i a,quad_labels p.toRows i b]

theorem weight_upper (p : SixBudget A L) (few : (quads L).card ≤ 1) :
    weighted A (fun z => extra (L z).card) ≤
      4*(mass A (triples L) + links A (twice L) (triples L)) +
        mass A (twice L) + 6*(quads L).card := by
  let w := fun z => extra (L z).card
  let U := supportOf w
  let V := U \ quads L
  have shape (z) (i : z ∈ V) : (L z).card = 2 ∨ (L z).card = 3 := by
    obtain ⟨u,n⟩ := mem_sdiff.mp i
    have pos : 0 < (L z).card - 1 := (mem_filter.mp u).2
    have ne : (L z).card ≠ 4 := fun e => n (mem_filter.mpr ⟨mem_univ _,e⟩)
    have := min_five p.thin z
    have := p.degree z
    omega
  have sub : triples L ⊆ V := by
    intro z i
    exact mem_sdiff.mpr ⟨triple_support L i,fun j => by
      have := mem_triple.mp i
      have four : (L z).card = 4 := (mem_filter.mp j).2
      omega⟩
  have rest : V \ triples L = twice L := by
    ext z
    simp only [V,U,w,supportOf,extra,mem_sdiff,mem_triple,quads,twice,mem_filter,mem_univ,true_and]
    have := p.degree z
    have := min_five p.thin z
    omega
  have split := TripleWalks.split_weight (w := w) A sub (by
    intro z i
    have := shape z i
    simp only [w,extra,mem_triple]
    split <;> omega)
  have part := links_split (G := A) (U := triples L)
    (show Disjoint (V \ triples L) (triples L) from sdiff_disjoint)
  rw [sdiff_union_of_subset sub,rest,links_self,links_flip A (triples L) (twice L),add_comm] at part
  rw [rest,part] at split
  rw [← restrict_total]
  change total A w U U ≤ _
  by_cases empty : quads L = ∅
  · have same : V = U := by simp [V,empty]
    rw [same] at split
    omega
  obtain ⟨x,i⟩ := nonempty_iff_ne_empty.mpr empty
  have one := eq_of_subset_of_card_le (singleton_subset_iff.mpr i) (by rw [card_singleton]; exact few)
  have val : w x = 3 := by simp [w,extra,(mem_filter.mp i).2]
  have u : x ∈ U := mem_filter.mpr ⟨mem_univ _,show 0 < w x by omega⟩
  have same : insert x V = U := by
    have eq : V = U.erase x := by ext z; simp [V,← one,and_comm]
    rw [eq,insert_erase u]
  have inc : neighborsIn A V x ⊆ neighborsIn A (twice L) x := by
    intro z j
    obtain ⟨r,e⟩ := mem_neighbors.mp j
    have := quad_neighbor p.toRows i (y := z) (mem_neighbors.mpr ⟨mem_univ _,e⟩)
    have := shape z r
    exact mem_neighbors.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,e⟩
  have hit := (card_le_card inc).trans (quad_limit p i)
  have unit (z) (j : z ∈ neighborsIn A V x) : w z = 1 := by
    have two : (L z).card = 2 := (mem_filter.mp (mem_neighbors.mp (inc j)).1).2
    simp [w,extra,two]
  have out : x ∉ V := fun j => (mem_sdiff.mp j).2 i
  have eq := LowPairs.total_add (A := A) (w := w) out
  rw [same,val,load,sum_congr rfl unit,sum_const,smul_eq_mul,mul_one] at eq
  have := card_pos.mpr ⟨x,i⟩
  omega

theorem matching_sum (p : SixBudget A L) :
    mass A (triples L) ≤ (triples L).card ∧
    2*links A (twice L) (triples L) + (twice L).card * mass A (triples L) ≤
      (twice L).card * (2*(triples L).card) := by
  have deg := triple_limit p
  have bound := sum_le_sum deg
  rw [sum_const,smul_eq_mul,mul_one] at bound
  refine ⟨bound,?_⟩
  have each (z) (_ : z ∈ twice L) :
      2*(neighborsIn A (triples L) z).card + mass A (triples L) ≤ 2*(triples L).card := by
    have := TripleWalks.missed_ends p.thin.tf deg z
    have := card_le_card (show neighborsIn A (triples L) z ⊆ triples L from filter_subset _ _)
    omega
  have t := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at t
  exact t

end Erdos151.MarkSums.SixBlanks
