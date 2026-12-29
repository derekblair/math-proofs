import MathProofs.Erdos151.RamseyLocalCover
import MathProofs.Erdos151.RamseyLocal74All
import MathProofs.Erdos151.RamseyTightFloors

/-! Two successive windows. The inner window supplies the one family
missing from the order-26 calculation. Each outer numbering rules out
six compatible rows. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local
variable {V : Type} [Fintype V]

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem window46 : Cover V 6 20 46 Inner := by
  refine cover (k := 5) 7 60 [(3,31),(4,25),(4,26),(4,27),(5,20),(5,21),(5,22)]
    (by decide) (by decide) (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro A S h n _ x i d c
    have := dual_size (G := A) i
    have low := (h.away i).sixteen (by omega)
    omega
  · exact via known15 allQ15E25 rfl rfl
  · exact via known15_26 allQ15E26 rfl rfl
  · exact via covered15_27 allQ15E27 rfl rfl
  · exact via known14 allQ14E20 rfl rfl
  · exact via covered14_21 allQ14E21 rfl rfl
  exact via covered14_22 allQ14E22 rfl rfl

theorem belowWindow {q d c b : ℕ} (floor : SixFloor q b) (order : 26 = q+d+1)
    (small : c < b) : AtCut V 7 26 74 d c Seven := by
  intro G S h size _ v i deg count
  have := dual_size (G := G) i
  have := floor (h.away i) (by omega)
  omega

theorem window74 : Cover V 7 26 74 Seven := by
  refine cover (k := 6) 6 114
    [(4,49),(4,50),(4,51),(4,52),(5,42),(5,43),(5,44),(5,45),(5,46),(6,36),(6,37),(6,38)]
    (by decide) (by decide) (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact belowWindow tight_six_floors.2.2 rfl (by decide)
  · exact belowWindow tight_six_floors.2.2 rfl (by decide)
  · exact via covered21_51 allQ21E51 rfl rfl
  · exact via covered21_52 allQ21E52 rfl rfl
  · exact belowWindow tight_six_floors.2.1 rfl (by decide)
  · exact belowWindow tight_six_floors.2.1 rfl (by decide)
  · exact via covered20_44 allQ20E44 rfl rfl
  · exact via covered20_45 allQ20E45 rfl rfl
  · refine advance (q := 20) (t := 23) ?_ rfl rfl
    intro A S h n m
    obtain ⟨g,u,r⟩ := window46 h n m
    exact ⟨g,u.1,r⟩
  · exact belowWindow tight_six_floors.1 rfl (by decide)
  · exact via covered19_37 allQ19E37 rfl rfl
  exact via covered19_38 allQ19E38 rfl rfl

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local
