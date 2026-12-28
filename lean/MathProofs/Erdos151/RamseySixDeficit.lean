import MathProofs.Erdos151.RamseySixFree
import MathProofs.Erdos151.RamseyOuterGain

/-! At 127 edges each blank outside the free set demands two units
of degree deficit outside the positive support. Two of these blanks
are adjacent, so the two demands have disjoint witnesses. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

def outside (i d : ℕ) := if i ≤ 1 then 8 - d else 0

theorem outside_min (p : SixBudget A L) (m : mass A univ = 254) :
    4 ≤ ∑ z, outside (L z).card (neighborsIn A univ z).card := by
  let S := blank L \ freeBlanks A L
  let f := fun z => outside (L z).card (neighborsIn A univ z).card
  have edge : ∃ x ∈ S, ∃ y ∈ S, A.Adj x y := by
    by_contra! none
    have ind : Independent A S := fun {x y} i j => none x i y j
    have cap := p.blanks.cap S sdiff_subset ind
    have sub : freeBlanks A L ⊆ blank L := filter_subset _ _
    unfold S at cap
    rw [card_sdiff_of_subset sub,p.six] at cap
    have := free_limit p
    omega
  have need (x) (i : x ∈ S) : 2 ≤ ∑ z ∈ neighborsIn A univ x, f z := by
    obtain ⟨u,no⟩ := mem_sdiff.mp i
    have line (z) (j : z ∈ neighborsIn A univ x) : 8 ≤ (neighborsIn A univ z).card + f z := by
      have small : (L z).card ≤ 1 := by
        by_contra! big
        exact no (positive_free p u big (mem_neighbors.mp j).2)
      simp only [f,outside,if_pos small]
      omega
    have t := sum_le_sum line
    rw [sum_add_distrib,sum_const,smul_eq_mul] at t
    have r := deficit_line p.thin x
    unfold rowsum at r
    have := p.thin.deg (mem_univ x)
    omega
  obtain ⟨x,i,y,j,e⟩ := edge
  have dis : Disjoint (neighborsIn A univ x) (neighborsIn A univ y) :=
    disjoint_left.mpr fun z u v => p.thin.tf (mem_univ _) (mem_univ _) (mem_univ z)
      e (mem_neighbors.mp u).2 (mem_neighbors.mp v).2
  have total := sum_le_sum_of_subset (f := f)
    (subset_univ (neighborsIn A univ x ∪ neighborsIn A univ y))
  rw [sum_union dis] at total
  exact le_trans (Nat.add_le_add (need x i) (need y j)) total

private theorem per_vertex : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    4*i + 6*zeroWt i + 2*(if i = 1 then 1 else 0) + 2*(if i = 4 then 1 else 0) +
      5*outside i d + 2*d ≤ gain i d + 22 := by decide +kernel

theorem gain_min (p : SixBudget A L) (m : mass A univ = 254)
    (s : (∑ z, (L z).card) = 41) : 22 + 2*(quads L).card ≤ gains A L := by
  have each (z : Point) (j : z ∈ univ) :
      4*(L z).card + 6*zeroWt (L z).card + 2*(if z ∈ once L then 1 else 0) +
        2*(if z ∈ quads L then 1 else 0) + 5*outside (L z).card (neighborsIn A univ z).card +
        2*(neighborsIn A univ z).card ≤ gain (L z).card (neighborsIn A univ z).card + 22 := by
    simp only [mem_once,quads,mem_filter,mem_univ,true_and]
    exact per_vertex (L z).card (by have := p.degree z; have := min_five p.thin z; omega)
      _ (p.thin.deg j) (min_five p.thin z) (p.degree z)
  have t := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin,p.count,p.six,s] at t
  have := outside_min p m
  unfold mass at m
  unfold gains
  omega

end Erdos151.MarkSums.SixBlanks
