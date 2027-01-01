import MathProofs.Erdos151.RamseyWalkWeights

/-! Bound the total weighted degree among the ten remaining units.
This counts incidences from triples twice and counts both orientations
of every edge between the remaining units. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

theorem exact_load (p : Five A L) (b : Balance A) (y : Point) :
    (neighborsIn A univ y).card + (∑ z ∈ neighborsIn A univ y, loss A z) =
      11 + (if y ∈ sixes A then 1 else 0) := by
  have per (z) (_ : z ∈ neighborsIn A univ y) :
      loss A z = 2*(if z ∈ sixes A then 1 else 0) + (if z ∈ sevens A then 1 else 0) := by
    have := p.floor z
    simp only [loss,mem_sixes,mem_sevens]
    split_ifs <;> omega
  rw [sum_congr rfl per,sum_add_distrib,← mul_sum,restrict_count,restrict_count,← add_assoc]
  exact b.exact_row y

private theorem local_cost (p : Five A L) (y : Point) :
    weight A L y * (∑ z ∈ neighborsIn A univ y, loss A z) +
      11 + 4*(if y ∈ triples L then 1 else 0) ≤
    (neighborsIn A univ y).card + (∑ z ∈ neighborsIn A univ y, loss A z) +
      4*weight A L y + 3*(if y ∈ sixes A then 1 else 0) := by
  have t := p.row y
  by_cases i : y ∈ triples L
  · have j := p.sub i
    rw [if_pos (mem_low.mpr (mem_sixes.mp j).le)] at t
    simp only [weight,if_pos i,if_pos j,zero_mul]
    omega
  rw [weight,if_neg i,if_neg i]
  have := p.floor y
  have := p.rows.thin.deg (mem_univ y)
  by_cases j : y ∈ sixes A
  · have b : Balance A := by
      rcases p.distribution with k|k
      · exact (i ((eq_of_subset_of_card_le p.sub (k.le.trans p.size.ge)).symm.subset j)).elim
      exact k
    have u := p.exact_load b y
    rw [if_pos j,mem_sixes.mp j] at u
    rw [if_pos j,show loss A y = 2 by rw [loss,mem_sixes.mp j]]
    omega
  rw [if_neg j]
  rw [mem_sixes] at j
  by_cases seven : (neighborsIn A univ y).card = 7
  · rw [show loss A y = 1 by rw [loss,seven],one_mul]
    omega
  rw [show loss A y = 0 by unfold loss; omega,zero_mul]
  omega

theorem upper (p : Five A L) :
    (∑ y, weight A L y * (∑ z ∈ neighborsIn A univ y, loss A z)) ≤ 38 + (sixes A).card := by
  have all := sum_le_sum (s := univ) fun y _ => p.local_cost y
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin,p.ten,p.size] at all
  have budget := supply p.rows.thin p.edges
  rw [sum_add_distrib] at budget
  have := card_le_card (show sixes A ⊆ low A from fun _ j => mem_low.mpr (mem_sixes.mp j).le)
  omega

theorem budget (p : Five A L) :
    (∑ y, weight A L y * rest A L y) + 22 ≤
      4 * mass A (triples L) + (sixes A).card := by
  have a := sum_le_sum (s := triples L) fun _ i => p.triple i
  simp_rw [p.distribute] at a
  rw [sum_const,smul_eq_mul,p.size,sum_add_distrib,← mul_sum] at a
  have eq (y : Point) (_ : y ∈ univ) :
      weight A L y * (∑ z ∈ neighborsIn A univ y, loss A z) =
        2*((neighborsIn A (triples L) y).card * weight A L y) + weight A L y * rest A L y := by
    rw [p.distribute]
    ring
  have b := p.upper
  rw [sum_congr rfl eq,sum_add_distrib,← mul_sum,← TripleWalks.by_middle] at b
  unfold rest at a
  unfold mass
  omega

end Erdos151.MarkSums.WalkDeficit.Five
