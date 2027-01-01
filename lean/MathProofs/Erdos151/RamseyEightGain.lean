import MathProofs.Erdos151.RamseySixDeficit

/-! At 127 edges a blank missing the positive support needs at least
two units of degree deficit outside it. Their gain exceeds the budget,
so every vertex outside the support has degree eight. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.EightDoubles
open Frozen TripleBlocks SixBlanks

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem gain_line : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    3*outside i d + 2*surcharge i d ≤ gain i d := by decide +kernel

private theorem missed_two (h : Rows A L) (m : mass A univ = 254)
    (few : blankLoad A L < (blank L).card) :
    2 ≤ ∑ z, outside (L z).card (neighborsIn A univ z).card := by
  let U := supportOf fun v => extra (L v).card
  have bound : links A (blank L) U ≤ blankLoad A L := by
    rw [links_flip]
    have cap := sum_le_sum_of_subset
      (f := fun v => (neighborsIn A (blank L) v).card * extra (L v).card) (subset_univ U)
    refine le_trans ?_ cap
    apply sum_le_sum
    intro v i
    have pos : 1 ≤ extra (L v).card := (mem_filter.mp i).2
    simpa only [mul_one] using Nat.mul_le_mul_left (neighborsIn A (blank L) v).card pos
  obtain ⟨x,_,zero⟩ : ∃ x ∈ blank L, (neighborsIn A U x).card = 0 := by
    by_contra! no
    have cost := sum_le_sum (s := blank L) fun x i => Nat.one_le_iff_ne_zero.mpr (no x i)
    rw [sum_const,smul_eq_mul,mul_one] at cost
    exact (not_le.mpr (lt_of_le_of_lt bound few)) cost
  let f := fun z => outside (L z).card (neighborsIn A univ z).card
  have line (z) (j : z ∈ neighborsIn A univ x) : 8 ≤ (neighborsIn A univ z).card + f z := by
    have small : (L z).card ≤ 1 := by
      by_contra! big
      have u : z ∈ U := mem_filter.mpr ⟨mem_univ _,show 0 < (L z).card - 1 by omega⟩
      have := card_pos.mpr (show (neighborsIn A U x).Nonempty from
        ⟨z,mem_neighbors.mpr ⟨u,(mem_neighbors.mp j).2⟩⟩)
      omega
    simp only [f,outside,if_pos small]
    omega
  have total := sum_le_sum line
  rw [sum_const,smul_eq_mul,sum_add_distrib] at total
  have need := deficit_line h.thin x
  unfold rowsum at need
  have := h.thin.deg (mem_univ x)
  refine le_trans ?_ (sum_le_sum_of_subset (f := f) (subset_univ (neighborsIn A univ x)))
  omega

theorem outside_cost (h : Rows A L) (m : mass A univ = 254) (t : (blank L).card = 5)
    (size : (supportOf fun v => extra (L v).card).card = 9)
    (base : 38 + 2*(blankLoad A L + gains A L) ≤
      weighted A (fun v => extra (L v).card) + mass A (blank L))
    (cap : mass A (blank L) ≤ 10)
    (tight : weighted A (fun v => extra (L v).card) ≤ 38 + 4*(∑ v, extraCost A L v)) :
    links A (supportOf fun v => extra (L v).card) univ ≤ 54 := by
  let U := supportOf fun v => extra (L v).card
  let f := fun z => outside (L z).card (neighborsIn A univ z).card
  have gain_bound : 3*(∑ z, f z) + 2*(∑ z, extraCost A L z) ≤ gains A L := by
    have total := sum_le_sum (s := univ) fun z i =>
      gain_line (L z).card (by have := min_five h.thin z; have := h.degree z; omega)
        _ (h.thin.deg i) (min_five h.thin z) (h.degree z)
    simp only [sum_add_distrib,← mul_sum] at total
    exact total
  have zero : (∑ z, f z) = 0 := by
    by_contra pos
    have two : 2 ≤ ∑ z, f z := missed_two h m (by omega)
    omega
  have line (z) (j : z ∈ univ \ U) : 8 ≤ (neighborsIn A univ z).card + f z := by
    have small : (L z).card ≤ 1 := by
      by_contra! big
      exact (mem_sdiff.mp j).2 (mem_filter.mpr ⟨mem_univ _,show 0 < (L z).card - 1 by omega⟩)
    simp only [f,outside,if_pos small]
    omega
  have total := sum_le_sum line
  change U.card = 9 at size
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ U),card_univ,Fintype.card_fin,
    size,sum_add_distrib] at total
  have := sum_le_sum_of_subset (f := f) (subset_univ (univ \ U))
  have split := sum_sdiff (f := fun z => (neighborsIn A univ z).card) (subset_univ U)
  unfold mass at m
  change (∑ z ∈ U, (neighborsIn A univ z).card) ≤ 54
  omega

end Erdos151.MarkSums.EightDoubles
