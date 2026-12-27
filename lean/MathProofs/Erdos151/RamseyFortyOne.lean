import MathProofs.Erdos151.RamseyFortyOneGain
import MathProofs.Erdos151.RamseyShortWeight

/-! With five blanks the ordered weight would have to exceed 36.
With six it would have to reach 48 with zero load on the blanks,
which in turn imposes the same upper bound of 36. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {X : Point → Finset Point} {L : Point → Label}

set_option synthInstance.maxSize 2048 in
theorem forty_one (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 252) (s : (∑ x, (L x).card) = 41)
    (counts : ((blank L).card = 5 ∧ (once L).card = 23) ∨
      ((blank L).card = 6 ∧ (once L).card = 21)) : False := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  obtain ⟨small,five,six⟩ := six_extra_gain h (g.mass_eq.trans m) s counts
  have high : 27 ≤ (blank L).card + (once L).card := by omega
  have many : 16 ≤ (once L).card := by omega
  have size : (triples L).card = 6 := by have := count_triples small; omega
  have few := few_contacts h counts
  obtain ⟨upper,below⟩ := short_weight h small size many high (by omega) (by omega)
  have lower := gain41 long ok g s (by omega)
  rcases counts with ⟨t,p⟩|⟨t,p⟩
  · rw [t,p] at lower
    have := below (.inl (by omega))
    have := five t
    omega
  rw [t,p] at lower
  have := six t
  have := below (.inr (by omega))
  omega

end Erdos151.MarkSums.TripleBlocks
