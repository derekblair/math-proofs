import MathProofs.Erdos151.RamseyJoin97
import MathProofs.Erdos151.RamseyBlock19E38
import MathProofs.Erdos151.RamseyBlock20E45

/-! Assemble the six inputs of the active-vertex argument.
The order-25 proof uses the single 18/30 table in place of 20/45. -/
open Finset
namespace Erdos151
namespace ActiveCuts.RowMasks.CutSearch.PackedCuts

variable {V : Type} [Fintype V]

theorem floor25 : Floor V 7 25 65 :=
  Slope97.floor25_of_19 block25_19_38

theorem floor27 : Floor V 7 27 83 :=
  Join97.floor27 block27_20_45

theorem floor28 : Floor V 7 28 93 :=
  Join97.floor28 block28_20_45

end ActiveCuts.RowMasks.CutSearch.PackedCuts

open ActiveCuts.RowMasks.CutSearch.PackedCuts
variable {V : Type} [Fintype V]

theorem active_inputs : ActiveCuts.Inputs V :=
  ⟨ramsey_seven23,floor25,floor26,floor27,floor28,
    ActiveCuts.NoSix.floor29 (V := V) ActiveCuts.RowMasks.no_six⟩

theorem ramsey_ten43 (S : Finset V) : RamseyOn S 43 10 :=
  (active_inputs (V := V)).ten43 S

theorem Thin.bound125 {G : SimpleGraph V} {T : Finset V}
    (h : Thin G T 8) (n : T.card = 34) : 250 ≤ mass G T :=
  (active_inputs (V := V)).edges34 h n

end Erdos151
