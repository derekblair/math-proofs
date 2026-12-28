import MathProofs.Erdos151.RamseyWalkBalance

/-! In the equality case, let M and N be the internal degree sums
of the sixes and sevens. Then N + 40 = 4M. Equality at M = 10
would give too many single contacts with an independent eight. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Balance
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {x : Point}

theorem at_six (p : Balance A) (i : x ∈ sixes A) :
    2*(neighborsIn A (sixes A) x).card + (neighborsIn A (sevens A) x).card = 6 := by
  have t := p.exact_row x
  rw [if_pos i,mem_sixes.mp i] at t
  omega

theorem at_seven (p : Balance A) (i : x ∈ sevens A) :
    2*(neighborsIn A (sixes A) x).card + (neighborsIn A (sevens A) x).card = 4 := by
  have t := p.exact_row x
  have out : x ∉ sixes A := by rw [mem_sixes,mem_sevens.mp i]; decide
  rw [if_neg out,mem_sevens.mp i] at t
  omega

theorem counts (p : Balance A) :
    2 * mass A (sixes A) + links A (sixes A) (sevens A) = 36 ∧
    mass A (sevens A) + 40 = 4 * mass A (sixes A) := by
  have a := sum_congr (s₁ := sixes A) rfl fun _ i => p.at_six i
  have b := sum_congr (s₁ := sevens A) rfl fun _ i => p.at_seven i
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,p.six] at a
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,p.seven,
    incidence_flip A (sevens A) (sixes A)] at b
  unfold links mass
  omega

private theorem not_zero (p : Balance A) (z : mass A (sevens A) = 0) : False := by
  let E := univ \ (sixes A ∪ sevens A)
  let D := E.filter fun y => (neighborsIn A (sixes A) y).card = 1
  have ind : Independent A (sevens A) := by
    intro y w i j e
    have a := single_le_sum (f := fun v => (neighborsIn A (sevens A) v).card)
      (fun _ _ => Nat.zero_le _) i
    have b := card_pos.mpr (show (neighborsIn A (sevens A) y).Nonempty from
      ⟨w,mem_neighbors.mpr ⟨j,e⟩⟩)
    unfold mass at z
    omega
  have row (y) (i : y ∈ E) :
      2*(neighborsIn A (sixes A) y).card + (neighborsIn A (sevens A) y).card = 3 := by
    have l : y ∉ sixes A := fun j => (mem_sdiff.mp i).2 (mem_union_left _ j)
    have r : y ∉ sevens A := fun j => (mem_sdiff.mp i).2 (mem_union_right _ j)
    have t := p.exact_row y
    rw [if_neg l] at t
    rw [mem_sixes] at l
    rw [mem_sevens] at r
    have := p.floor y
    have := p.thin.deg (mem_univ y)
    omega
  have dis : Disjoint D (sevens A) := disjoint_left.mpr fun _ i j =>
    (mem_sdiff.mp (mem_filter.mp i).1).2 (mem_union_right _ j)
  have lim := (p.thin.restrict (subset_univ (D ∪ sevens A))).into_maximum p.seven ind dis
  have one (y) (i : y ∈ D) : (neighborsIn A (sevens A) y).card = 1 := by
    obtain ⟨m,n⟩ := mem_filter.mp i
    have := row y m
    omega
  rw [sum_congr rfl one,sum_const,smul_eq_mul] at lim
  have all : links A (sixes A) univ = 36 := by
    rw [links,sum_congr (s₁ := sixes A) rfl (fun _ i => mem_sixes.mp i),
      sum_const,smul_eq_mul,p.six]
  have sep : Disjoint (sixes A) (sevens A) := by
    apply disjoint_left.mpr
    intro y i j
    have := mem_sixes.mp i
    have := mem_sevens.mp j
    omega
  have eq := links_add (G := A) (U := sixes A)
    (show Disjoint E (sixes A ∪ sevens A) from sdiff_disjoint)
  rw [show E ∪ (sixes A ∪ sevens A) = univ from sdiff_union_of_subset (subset_univ _),
    links_flip A univ,all,links_add sep,links_self,links_flip A (sevens A)] at eq
  have card : links A E (sixes A) = D.card := by
    have each (y) (i : y ∈ E) :
        (neighborsIn A (sixes A) y).card =
          if (neighborsIn A (sixes A) y).card = 1 then 1 else 0 := by
      have := row y i
      split <;> omega
    rw [links,sum_congr rfl each,← card_filter]
  obtain ⟨a,b⟩ := p.counts
  omega

theorem twelve (p : Balance A) : 12 ≤ mass A (sixes A) := by
  have := p.counts.2
  obtain ⟨_,even⟩ := mass_even A (sixes A)
  by_contra! small
  exact p.not_zero (by omega)

end Erdos151.MarkSums.WalkDeficit.Balance
