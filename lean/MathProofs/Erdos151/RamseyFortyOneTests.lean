import MathProofs.Erdos151.RamseySevenBlankTests
import MathProofs.Erdos151.RamseyFortyOne
import MathProofs.Erdos151.RamseyForty127

/-! Remove two private counts at 126 edges and 41 incidences
and again at 127 edges and 40 incidences. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

theorem private_alternative {t p : ℕ} (blanks : t ≤ 8) (cap : p ≤ 24)
    (five : t = 5 → p ≤ 23) (six : t = 6 → p ≤ 21)
    (seven : t = 7 → p ≤ 18) (eight : t = 8 → p ≤ 15)
    (high : 32 < 2*t+p) : (t = 5 ∧ p = 23) ∨ (t = 6 ∧ p = 21) := by
  have cases : t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
  rcases cases with a|a|a|a
  · have := five a
    omega
  · have := six a
    omega
  · have := seven a
    omega
  have := eight a
  omega

def fortyOnePass (m t p s : ℕ) : Prop :=
  rowUnionPass m t p s ∧ (t = 7 → p ≤ 18) ∧
    ((m = 252 ∧ s = 41) ∨ (m = 254 ∧ s = 40) → 2*t+p ≤ 32)

def SparseAfterFortyOne : Prop := SparseWithMass fortyOnePass

set_option synthInstance.maxSize 2048 in
theorem SparseAfterFortyOne.reduce (test : SparseAfterFortyOne) :
    SparseAfterSevenBlanks := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (a) := (inv.1.1.1.1.1 a).1
    refine ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous.1,previous.2,?_⟩)
    intro layer
    by_contra! high
    have h := of_layer r ok
    have counts := private_alternative inv.1.1.1.1.2.1 h.singleton_count.2
      (five_private long ok) (h.reserve_caps (covers_blanks ok)).1 previous.2 previous.1.2.1 high
    rcases layer with ⟨m,s⟩|⟨m,s⟩
    · exact TripleBlocks.forty_one long ok m s counts
    exact TripleBlocks.forty127 long ok m s counts

end MarkSums
open MarkSums

theorem bound_from_forty_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterFortyOne)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_seven_blanks G hk n h short (SparseAfterFortyOne.reduce sparse) first second

end Erdos151
