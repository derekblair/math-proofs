import MathProofs.Erdos151.RamseyFiveExtraGain
import MathProofs.Erdos151.RamseyFortyOneGain

/-! If fewer than six contacts join the blanks to positive vertices,
some deficient neighbor of a blank must lie outside the positive
support. Retain its entire gain in addition to the label charges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem gain_line {i d : ℕ} (lo : 5 ≤ d) (hi : d ≤ 8) (cap : d+i ≤ 9) :
    2*surcharge i d + (if i ≤ 1 ∧ d < 8 then 3 else 0) ≤ gain i d := by
  have small : i ≤ 4 := by omega
  interval_cases d <;> interval_cases i <;> first | decide | omega

theorem outer_gain (h : Rows A L) :
    2*(∑ z, extraCost A L z) +
      (∑ z, if (L z).card ≤ 1 ∧ (neighborsIn A univ z).card < 8 then 3 else 0) ≤
        gains A L := by
  have total := sum_le_sum (s := univ) fun z i =>
    gain_line (min_five h.thin z) (h.thin.deg i) (h.degree z)
  rw [sum_add_distrib,← mul_sum] at total
  exact total

theorem missed_gain (h : Rows A L) (upper : mass A univ ≤ 256)
    (few : links A (blank L) (supportOf fun y => extra (L y).card) < (blank L).card) :
    2*(∑ z, extraCost A L z) + 3 ≤ gains A L := by
  let U := supportOf fun y => extra (L y).card
  have miss : ∃ x ∈ blank L, (neighborsIn A U x).card = 0 := by
    by_contra! no
    have cost := sum_le_sum (s := blank L) fun x i =>
      Nat.one_le_iff_ne_zero.mpr (no x i)
    rw [sum_const,smul_eq_mul,mul_one] at cost
    exact (not_le.mpr few) cost
  obtain ⟨x,i,zero⟩ := miss
  have need := deficient_neighbor h.thin upper x
  rw [← card_filter] at need
  obtain ⟨z,m⟩ := card_pos.mp need
  obtain ⟨j,low⟩ := mem_filter.mp m
  have tiny : (L z).card ≤ 1 := by
    by_contra! big
    have u : z ∈ U := mem_filter.mpr ⟨mem_univ _,show 0 < (L z).card - 1 by omega⟩
    have := card_pos.mpr (show (neighborsIn A U x).Nonempty from
      ⟨z,mem_neighbors.mpr ⟨u,(mem_neighbors.mp j).2⟩⟩)
    omega
  have pay := single_le_sum
    (f := fun y => if (L y).card ≤ 1 ∧ (neighborsIn A univ y).card < 8 then 3 else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ z)
  rw [if_pos (And.intro tiny low)] at pay
  have := outer_gain h
  omega

/-- At six blanks and 21 private vertices retain both lower bounds
on the weight, one with the actual sum of all row contacts. -/
def SixLedger (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  let w := weighted A (fun y => extra (L y).card)
  20 + blankLoad A L + 2*gains A L ≤ w ∧
    (∑ a, links A (blank L) (row L a)) + blankLoad A L + 2*gains A L ≤ w + 22

set_option synthInstance.maxSize 2048 in
theorem six_ledger40 {X : Point → Finset Point} (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (t : (blank L).card = 6) (p : (once L).card = 21) (s : (∑ z, (L z).card) = 40) :
    SixLedger g.graph L := by
  have a := gain_through41 long ok g (by omega) (by omega)
  have b := contact_gain long ok g (by omega)
  rw [t,p,s] at a
  rw [t,s] at b
  exact ⟨by omega,by omega⟩

end Erdos151.MarkSums.TripleBlocks
