import MathProofs.Erdos151.RamseyLocal65All
import MathProofs.Erdos151.RamseyTightFloors

/-! The same family at 19 vertices supplies a continuation
at order 25 and a lower bound for seven restored rows. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Next

variable {V : Type} [Fintype V]

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem window39 : Cover V 6 19 39 Joint := by
  refine cover (k := 5) 4 62 [(3,25),(3,26),(3,27),(4,20),(4,21),(4,22),(5,15)]
    (by decide) (by decide) (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via known15 allQ15E25 rfl rfl
  · exact via known15_26 allQ15E26 rfl rfl
  · exact via covered15_27 allQ15E27 rfl rfl
  · exact via known14 allQ14E20 rfl rfl
  · exact via covered14_21 allQ14E21 rfl rfl
  · exact via covered14_22 allQ14E22 rfl rfl
  exact via covered13_15 allQ13E15 rfl rfl

theorem five_rows : Cover V 6 19 39 (Step NoSeven 6 5 21 25) := by
  intro A S h n m
  obtain ⟨g,u,r⟩ := window39 h n m
  exact ⟨g,u.1,r⟩

theorem seven_rows {G : SimpleGraph V} {S : Finset V} {v : V} (h : Thin G S 7)
    (n : S.card = 27) (m : mass G S ≤ 170) (i : v ∈ S)
    (d : (neighborsIn G S v).card = 7) (c : mass G (dual G S v) = 78) : False := by
  have := dual_size (G := G) i
  obtain ⟨g,u,f,r⟩ := window39 (h.away i) (by omega) c
  exact Costly.exclude u.2.1 h i r d (by omega)

theorem below65 {q d c b : ℕ} (floor : SixFloor q b) (order : 25 = q+d+1)
    (small : c < b) : AtCut V 7 25 65 d c NoSeven := by
  intro G S h size _ v i deg count
  have := dual_size (G := G) i
  have := floor (h.away i) (by omega)
  omega

theorem window65 : Cover V 7 25 65 NoSeven := by
  refine cover (k := 6) 7 94
    [(4,42),(4,43),(4,44),(5,36),(5,37),(5,38),(5,39),(6,30),(6,31)]
    (by decide) (by decide) (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact below65 tight_six_floors.2.1 rfl (by decide)
  · exact below65 tight_six_floors.2.1 rfl (by decide)
  · exact via covered20_44 allQ20E44 rfl rfl
  · exact below65 tight_six_floors.1 rfl (by decide)
  · exact via covered19_37 allQ19E37 rfl rfl
  · exact via covered19_38 allQ19E38 rfl rfl
  · exact advance (t := 21) five_rows rfl rfl
  · exact via covered18_30 allQ18E30 rfl rfl
  exact via covered18_31 allQ18E31 rfl rfl

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Next
