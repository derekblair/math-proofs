import MathProofs.Erdos151.RamseyEndpointGainNine
import MathProofs.Erdos151.RamseyForkFull

/-! Eight doubles give sixteen occurrences on six marks. The line
through frequencies two and three bounds the number of disjoint
ordered pairs by 28. Each disjoint pair can supply an edge or one
walk of length two through another double. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point}

private theorem frequency_five (f : ℕ) : 5*f ≤ f*f+6 := by
  rcases (show f ≤ 2 ∨ 3 ≤ f by omega) with low|high
  · interval_cases f <;> norm_num
  nlinarith

theorem DoubleLabels.twelve_edges (h : Rows A L) (size : D.card = 8)
    (two : ∀ z ∈ D, (L z).card = 2) (inj : Set.InjOn L ↑D) :
    3*mass A D ≤ 76 ∧ mass A D ≤ 24 := by
  have pairs := DoubleLabels.available_line two inj frequency_five
  have walks := DoubleLabels.walk_mass h two inj
  rw [size] at pairs walks
  obtain ⟨_,even⟩ := mass_even A D
  constructor <;> omega

theorem eight_double_weight (h : Rows A L) (tp : (blank L).card + (once L).card = 26)
    (st : (∑ x, (L x).card) + (blank L).card = 42) (high : 23 ≤ (once L).card) :
    weighted A (fun x => extra (L x).card) ≤ 24 := by
  let U := supportOf fun x => extra (L x).card
  have size : U.card = 8 := by unfold U; rw [LowPairs.extra_support,tp]
  have two (x) (i : x ∈ U) : (L x).card = 2 := by
    have : 0 < (L x).card - 1 := (mem_filter.mp i).2
    have := label_limit L x
    omega
  have inj : Set.InjOn L ↑U := by
    intro x i y j same
    by_contra ne
    exact TripleBlocks.distinct_pairs h high (mem_filter.mpr ⟨mem_univ _,two x i⟩)
      (mem_filter.mpr ⟨mem_univ _,two y j⟩) ne same
  have one (x) (i : x ∈ U) : extra (L x).card = 1 := by rw [two x i,show extra 2 = 1 by rfl]
  rw [← Heavy.restrict_total,LowPairs.unit_total (D := U) (w := fun x => extra (L x).card) one]
  exact (DoubleLabels.twelve_edges h size two inj).2

end Erdos151.MarkSums
