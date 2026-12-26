import MathProofs.Erdos151.RamseyTightFloors
import MathProofs.Erdos151.RamseyCutTests

/-! The reduction from 121 edges now consumes only the layer tests. -/
open Finset
open scoped Classical
namespace Erdos151

theorem Thin.bound121 {W : Type} [Fintype W] {A : SimpleGraph W} {T : Finset W}
    (h : Thin A T 8) (n : T.card = 34) : 242 ≤ mass A T :=
  h.cut121 n tight_six_floors.2.1

theorem bound_from_121_tests {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : OrientedShortFrom 121) (sparse : PartnerTestSeven 121 130)
    (first : PartnerTestSeven 131 131) (second : PartnerTestOpen 132 132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_twenty G hk n h tight_six_floors.2.1 short sparse first second

end Erdos151
