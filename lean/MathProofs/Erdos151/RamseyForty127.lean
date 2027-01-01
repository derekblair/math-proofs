import MathProofs.Erdos151.RamseyFortyOneGain
import MathProofs.Erdos151.RamseyQuadForty
import MathProofs.Erdos151.RamseyFiveTripleWeight

/-! The same two private counts at the next edge count and one
fewer incidence would need too much weight on five triples. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {X : Point → Finset Point} {L : Point → Label}

set_option synthInstance.maxSize 2048 in
theorem forty127 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 254) (s : (∑ x, (L x).card) = 40)
    (counts : ((blank L).card = 5 ∧ (once L).card = 23) ∨
      ((blank L).card = 6 ∧ (once L).card = 21)) : False := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  have paid := contact_gain long ok g (by omega)
  have small := quad_forty h (covers_blanks ok) (g.mass_eq.trans m) s counts (by omega)
  have gain := five_extra_gain h (g.mass_eq.trans m) s (by omega)
  have lower := gain_through41 long ok g (by omega) (by omega)
  obtain ⟨five,six⟩ := five_weight h small s counts
  rcases counts with ⟨t,p⟩|⟨t,p⟩
  · rw [t,p] at lower
    have := five t
    omega
  rw [t,p] at lower
  obtain ⟨high,light⟩ := six t
  have := light (by omega)
  omega

end Erdos151.MarkSums.TripleBlocks
