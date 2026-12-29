import MathProofs.Erdos151.RamseyLocal66All
import MathProofs.Erdos151.RamseyCuts128

/-! At 66 edges on 25 vertices the line of slope eight needs
one new inner family. The 19-vertex images from the earlier
39-edge search already carry the other large branch. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Wide

variable {V : Type} [Fintype V]

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem window32 : Cover V 6 18 32 To25 := by
  refine cover (k := 5) 4 50 [(3,20),(3,21),(4,15),(4,16)]
    (by decide) (by decide) (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact via known14 allQ14E20 rfl rfl
  · exact via covered14_21 allQ14E21 rfl rfl
  · exact via covered13_15 allQ13E15 rfl rfl
  exact via covered13_16 allQ13E16 rfl rfl

theorem from39 : Cover V 6 19 39 (Step Test66 6 5 22 25) := by
  intro A S h n m
  obtain ⟨g,u,r⟩ := Next.window39 h n m
  exact ⟨g,u.2.2.2,r⟩

theorem below66 {q d c b : ℕ} (floor : SixFloor q b) (order : 25 = q+d+1)
    (small : c < b) : AtCut V 7 25 66 d c Test66 := by
  intro G S h size _ v i deg count
  have := dual_size (G := G) i
  have := floor (h.away i) (by omega)
  omega

theorem window66 : Cover V 7 25 66 Test66 := by
  refine cover (k := 6) 8 90
    [(4,42),(4,43),(4,44),(5,36),(5,37),(5,38),(5,39),(6,30),(6,31),(6,32)]
    (by decide) (by decide) (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact below66 tight_six_floors.2.1 rfl (by decide)
  · exact below66 tight_six_floors.2.1 rfl (by decide)
  · exact via covered20_44 allQ20E44 rfl rfl
  · exact below66 tight_six_floors.1 rfl (by decide)
  · exact via covered19_37 allQ19E37 rfl rfl
  · exact via covered19_38 allQ19E38 rfl rfl
  · exact advance (t := 22) from39 rfl rfl
  · exact via covered18_30 allQ18E30 rfl rfl
  · exact via covered18_31 allQ18E31 rfl rfl
  exact advance (t := 28) window32 rfl rfl

theorem unique_cut {G : SimpleGraph V} {S : Finset V} {v : V}
    (h : Thin G S 8) (sz : S.card = 34) (m : v ∈ S) (cut : cut66 G S v) :
    ∃ f, Layout G (dual G S v) exceptional f := by
  obtain ⟨d,c⟩ := cut
  have := dual_size (G := G) m
  obtain ⟨g,u,f,r⟩ := window66 (h.away m) (by omega) c
  rcases u with early|⟨short|wide|rfl,_⟩
  · have := r.spoke_bound h m early
    omega
  · exact (not_lt_of_ge d.ge (r.spoke_bound h m short)).elim
  · exact (r.no_wide h sz m d wide).elim
  exact ⟨f,r⟩

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Wide
