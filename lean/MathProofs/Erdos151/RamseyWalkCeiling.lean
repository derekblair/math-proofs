import MathProofs.Erdos151.RamseyWalkMass

/-! Bound walks from a six to other sixes using both the common
neighbor bound and the internal degree cap three. The sevens
then have too few edges for three of them to miss all sixes. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Balance
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {x : Point}

theorem fourteen (p : Balance A) : mass A (sixes A) ≤ 14 := by
  let T := sixes A
  have at_most (y) (j : y ∈ T) : (neighborsIn A T y).card ≤ 3 := by
    have t := p.at_six j
    change (neighborsIn A (sixes A) y).card ≤ 3
    omega
  have each (y) (i : y ∈ T) :
      rowsum A T y + 4*(neighborsIn A T y).card ≤
        (neighborsIn A T y).card * (neighborsIn A T y).card + 10 := by
    have a := sum_le_sum (s := neighborsIn A T y) fun z j =>
      at_most z (mem_neighbors.mp j).1
    rw [sum_const,smul_eq_mul] at a
    change rowsum A T y ≤ _ at a
    have cap (z) (j : z ∈ dual A T y) : (label A T y z).card ≤ 2 := by
      have sub : label A T y z ⊆ label A univ y z := fun _ r =>
        mem_label.mpr ⟨mem_univ _,(mem_label.mp r).2⟩
      have := card_le_card sub
      have := LowPairs.common p.thin (mem_dual.mp j).2.1.symm (mem_sixes.mp i).le
        (mem_sixes.mp (mem_dual.mp j).1).le (by decide)
      omega
    have b := sum_le_sum cap
    rw [sum_const,smul_eq_mul] at b
    have := (p.thin.restrict (subset_univ T)).cross i
    have := dual_size (G := A) i
    have n : T.card = 6 := p.six
    have line : ∀ d ≤ 3, ∀ r ≤ d*3, r+d ≤ 10 → r+4*d ≤ d*d+10 := by decide +kernel
    exact line _ (at_most y i) _ a (by omega)
  have total := sum_le_sum each
  rw [sum_add_distrib,rowsum_total,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,
    show T.card = 6 from p.six] at total
  obtain ⟨_,even⟩ := mass_even A T
  change mass A T ≤ 14
  unfold mass at even ⊢
  omega

theorem misses (p : Balance A) {C : Finset Point} (sub : C ⊆ sevens A)
    (miss : ∀ y ∈ C, (neighborsIn A (sixes A) y).card = 0) : C.card ≤ 2 := by
  by_contra! big
  obtain ⟨B,inc,three⟩ := exists_subset_card_eq (show 3 ≤ C.card by omega)
  have row (y) (i : y ∈ B) : (neighborsIn A (sevens A) y).card = 4 := by
    have := p.at_seven (sub (inc i))
    have := miss y (inc i)
    omega
  have cost : links A B (sevens A) = 12 := by
    rw [links,sum_congr rfl row,sum_const,smul_eq_mul,three]
  have dis : Disjoint B (sevens A \ B) :=
    disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 i
  have all : B ∪ (sevens A \ B) = sevens A := by
    rw [union_comm,sdiff_union_of_subset (inc.trans sub)]
  have eq := links_split (G := A) (U := B) dis
  rw [all,links_self,cost] at eq
  have split := links_join (G := A) dis
  rw [all] at split
  have cap := LowPairs.mass_bound p.thin.tf B
  rw [three] at cap
  have := p.counts.2
  have := p.fourteen
  omega

end Erdos151.MarkSums.WalkDeficit.Balance
