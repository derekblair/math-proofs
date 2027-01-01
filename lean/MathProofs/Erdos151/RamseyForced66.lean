import MathProofs.Erdos151.RamseyCover66

/-! The sole surviving list on the exceptional table has 56
entries. Only position 12 in the first row can be omitted. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Wide

def enlarged : Graph :=
  [4813, 413746, 533593, 2752787, 4229676, 5260344, 8454535, 25430054]

def required : Graph :=
  [717, 413746, 533593, 2752787, 4229676, 5260344, 8454535, 25430054]

set_option maxRecDepth 131072
set_option maxHeartbeats 800000000
set_option Elab.async false

theorem unique_rows : survivors exceptional 7 8 54 true = [enlarged] := by decide +kernel

theorem over54 : Costly exceptional 7 8 54 := by
  intro xs mem
  rw [unique_rows,List.mem_singleton] at mem
  subst xs
  decide +kernel

theorem necessary :
    ∀ j < required.length, ∀ i < exceptional.length,
      (required.getD j 0).testBit i = true →
      i ∈ forcedBits exceptional.length (tightTests exceptional 7 enlarged) (enlarged.getD j 0) := by
  decide +kernel

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Wide

namespace Erdos151
open ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Wide

theorem Thin.floor129 {V : Type} [Fintype V] {A : SimpleGraph V} {S : Finset V}
    (h : Thin A S 8) (n : S.card = 34) : 258 ≤ mass A S := by
  by_contra! low
  refine (not_lt_of_ge (h.bound129 n ?_)) low
  intro v i cut
  obtain ⟨f,r⟩ := unique_cut h n i cut
  exact over54.exclude h i r cut.1 (by have := cut.2; omega)

end Erdos151
