import MathProofs.Erdos151.RamseyBudget127Rows

/-! Count walks out of a tight six. Each neighbor costs at least
one after the return, and every six or seven costs one more.
With five or more sixes this forces two neighbors of degree six. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {x : Point}

private theorem last_cost : ∀ d ≤ 8, ∀ r ≤ d, 5 ≤ r →
    (d-r)*(8-d) ≤ (if d = 7 then 1 else 0) + 2*(if r = 5 then 1 else 0) :=
  by decide +kernel

theorem walk127 (h : Thin A univ 8) (m : mass A univ = 254)
    (none : ∀ y, ¬ refund A y) (t : tight A x) :
    4 + (neighborsIn A (sixes A) x).card + 2*(neighborsIn A (sevens A) x).card ≤
      (sevens A).card := by
  obtain ⟨d,cut⟩ := t
  have n : (dual A univ x).card = 27 := by
    have size := dual_size (G := A) (mem_univ x)
    rw [card_univ,Fintype.card_fin] at size
    omega
  obtain ⟨lo,one⟩ := (h.away (mem_univ x)).rare83 n cut
  have upper (z) (i : z ∈ dual A univ x) :
      (label A univ x z).card * loss A z ≤
        (if z ∈ sevens A then 1 else 0) +
        2*(if (neighborsIn A (dual A univ x) z).card = 5 then 1 else 0) := by
    have eq := degree_split i
    have bound := last_cost _ (h.deg (mem_univ z))
      (neighborsIn A (dual A univ x) z).card (by omega) (lo z i)
    rw [show (neighborsIn A univ z).card - (neighborsIn A (dual A univ x) z).card =
      (label A univ x z).card by omega] at bound
    simpa only [loss,mem_sevens] using bound
  have cap := sum_le_sum upper
  rw [sum_add_distrib,← mul_sum,← card_filter,← card_filter] at cap
  have sub : ((dual A univ x).filter (· ∈ sevens A)) ⊆
      sevens A \ neighborsIn A (sevens A) x := by
    intro y i
    obtain ⟨p,s⟩ := mem_filter.mp i
    exact mem_sdiff.mpr ⟨s,fun j => (mem_dual.mp p).2.2 (mem_neighbors.mp j).2⟩
  have size := card_le_card sub
  have := card_sdiff_add_card_eq_card
    (show neighborsIn A (sevens A) x ⊆ sevens A from filter_subset _ _)
  have lower (y) (i : y ∈ neighborsIn A univ x) :
      1 + (if y ∈ sixes A then 1 else 0) + (if y ∈ sevens A then 1 else 0) ≤
        ∑ z ∈ neighborsIn A (dual A univ x) y, loss A z := by
    have hit : x ∈ neighborsIn A univ y :=
      mem_neighbors.mpr ⟨mem_univ _,(mem_neighbors.mp i).2.symm⟩
    have same : @Finset.erase Point (fun a b => Classical.propDecidable (a = b))
        (neighborsIn A univ y) x = (neighborsIn A univ y).erase x := by
      ext
      simp only [mem_erase]
    rw [h.row (mem_univ x) i,same]
    have tail := sum_erase_add (neighborsIn A univ y) (loss A) hit
    rw [show loss A x = 2 by rw [loss,d]] at tail
    have := demand127 h m none y
    omega
  have need := sum_le_sum lower
  rw [sum_add_distrib,sum_add_distrib,restrict_count,restrict_count,
    sum_const,smul_eq_mul,d,TripleWalks.by_middle] at need
  unfold label at cap
  omega

theorem two_neighbors127 (h : Thin A univ 8) (m : mass A univ = 254)
    (none : ∀ y, ¬ refund A y) (many : 5 ≤ (sixes A).card) (t : tight A x) :
    1 < (neighborsIn A (sixes A) x).card := by
  have bound := walk127 h m none t
  have dist := distribution127 h m none
  have each (y) (_ : y ∈ neighborsIn A univ x) :
      loss A y = 2*(if y ∈ sixes A then 1 else 0) + (if y ∈ sevens A then 1 else 0) := by
    have := no_fives127 h m none y
    simp only [loss,mem_sixes,mem_sevens]
    split_ifs <;> omega
  have eq := around h x
  rw [sum_congr rfl each,sum_add_distrib,← mul_sum,restrict_count,restrict_count] at eq
  have := h.mass_split (mem_univ x)
  obtain ⟨d,cut⟩ := t
  omega

end Erdos151.MarkSums.WalkDeficit
