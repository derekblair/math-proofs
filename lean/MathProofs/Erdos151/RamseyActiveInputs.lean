import MathProofs.Erdos151.RamseyBudgetFloor
import MathProofs.Erdos151.RamseyBlock19E38
import MathProofs.Erdos151.RamseyBlock20E45
import MathProofs.Erdos151.RamseyBlock21E51
import MathProofs.Erdos151.RamseySeven23

/-! Assemble the six inputs of the active-vertex argument.
Four of the fourteen cuts follow directly from the earlier windows. -/
open Finset
namespace Erdos151
namespace ActiveCuts.RowMasks.CutSearch.PackedCuts

variable {V : Type} [Fintype V]

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem floor25 : Floor V 7 25 65 := by
  refine from_cuts (n := 25) (e := 64) 4 108 [(4,44),(4,45),(5,37),(5,38)]
    (by decide) (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact via_budget covered20_44 block25_20_44 rfl rfl
  · exact via_budget covered20_45 block25_20_45 rfl rfl
  · exact via_budget covered19_37 block25_19_37 rfl rfl
  exact via_budget covered19_38 block25_19_38 rfl rfl

theorem floor27 : Floor V 7 27 83 := by
  refine from_cuts (n := 27) (e := 82) 10 104 [(5,51),(6,44),(6,45),(7,37)]
    (by decide) (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact via_budget covered21_51 block27_21_51 rfl rfl
  · exact via_window (q := 20) rfl (by decide) (by decide) (by decide) (by decide)
  · exact via_budget covered20_45 block27_20_45 rfl rfl
  exact via_budget covered19_37 block27_19_37 rfl rfl

theorem floor28 : Floor V 7 28 93 := by
  refine from_cuts (n := 28) (e := 92) 13 99 [(6,51),(6,52),(7,44),(7,45)]
    (by decide) (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact via_window (q := 21) rfl (by decide) (by decide) (by decide) (by decide)
  · exact via_window (q := 21) rfl (by decide) (by decide) (by decide) (by decide)
  · exact via_window (q := 20) rfl (by decide) (by decide) (by decide) (by decide)
  exact via_budget covered20_45 block28_20_45 rfl rfl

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
