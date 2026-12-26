import MathProofs.Erdos151.RamseySevenFinal
import MathProofs.Erdos151.RamseyContactProofs

/-! The fourth excluded count triple through 131 edges. -/
open Finset
open scoped Classical
namespace Erdos151
open Frozen

theorem Cnt.covered_seven : Cnt.Covered37 :=
  Cnt.contact_cases.last.lastTwo.covered

theorem Frozen.seven_triple {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (long : ∀ i, 6 ≤ (row L i).card) (hm : (∑ i, (X i).card) ≤ 262)
    (hc : Frozen.SevenTriple L) : False :=
  Cnt.covered_seven.no_labeling ok hm long hc.1 hc.2.1 hc.2.2

/-- Only the other triples need to be checked in the two fields below 132 edges. -/
theorem bound_from_four_triples {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : OrientedShort34) (sparse : PartnerTestSeven 119 130)
    (first : PartnerTestSeven 131 131) (second : PartnerTestOpen 132 132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_contact_cases G hk n h Cnt.contact_cases short sparse first second

end Erdos151
