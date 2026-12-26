import MathProofs.Erdos151.RamseyPackTwentySix
import MathProofs.Erdos151.RamseyTightFloors

/-! A classification at the sharp edge floor for order 26 and cap seven.
The line (10,90) uses the two sharp floors at 19 and 20. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts

variable {V : Type} [Fintype V]

theorem below_six_floor {q d c b : ℕ} (floor : SixFloor q b) (order : 26 = q+d+1)
    (small : c < b) : Branch V 7 26 73 d c family26_73 := by
  intro G S h size _ v i deg count
  have := dual_size (G := G) i
  have := floor (h.away i) (by omega)
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem covered26_73 : Known V 7 26 73 family26_73 := by
  refine assemble (k := 6) 10 90 [(5,42),(5,43),(5,44),(6,36),(6,37),(6,38),(7,30)]
    (by decide) (by decide) (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact below_six_floor tight_six_floors.2.1 rfl (by decide)
  · exact below_six_floor tight_six_floors.2.1 rfl (by decide)
  · exact case26_73_20_44
  · exact below_six_floor tight_six_floors.1 rfl (by decide)
  · exact case26_73_19_37
  · exact case26_73_19_38
  exact case26_73_18_30

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts
