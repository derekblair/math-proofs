import MathProofs.Erdos151.RamseyLocal75All
import MathProofs.Erdos151.RamseyFloor128

/-! The larger branches use the numberings for 19/39 and 20/46
already used at 25/65 and 26/74. Both now support another deletion. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last

variable {V : Type} [Fintype V]

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem from_twenty : Cover V 6 20 46 (Step Next.NoSeven 6 5 24 26) := by
  intro A S h n m
  obtain ⟨g,u,r⟩ := window46 h n m
  exact ⟨g,u.2,r⟩

theorem from_nineteen : Cover V 6 19 39 (Step Next.NoSeven 6 6 30 26) := by
  intro A S h n m
  obtain ⟨g,u,r⟩ := Next.window39 h n m
  exact ⟨g,u.2.2.1,r⟩

theorem below75 {q d c b : ℕ} (floor : SixFloor q b) (order : 26 = q+d+1)
    (small : c < b) : AtCut V 7 26 75 d c Next.NoSeven := by
  intro G S h size _ v i deg count
  have := dual_size (G := G) i
  have := floor (h.away i) (by omega)
  omega

theorem window75 : Cover V 7 26 75 Next.NoSeven := by
  refine cover (k := 6) 8 104
    [(4,49),(4,50),(4,51),(5,42),(5,43),(5,44),(5,45),(5,46),
      (6,36),(6,37),(6,38),(6,39),(7,30)]
    (by decide) (by decide) (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact below75 tight_six_floors.2.2 rfl (by decide)
  · exact below75 tight_six_floors.2.2 rfl (by decide)
  · exact via covered21_51 allQ21E51 rfl rfl
  · exact below75 tight_six_floors.2.1 rfl (by decide)
  · exact below75 tight_six_floors.2.1 rfl (by decide)
  · exact via covered20_44 allQ20E44 rfl rfl
  · exact via covered20_45 allQ20E45 rfl rfl
  · exact advance (t := 24) from_twenty rfl rfl
  · exact below75 tight_six_floors.1 rfl (by decide)
  · exact via covered19_37 allQ19E37 rfl rfl
  · exact via covered19_38 allQ19E38 rfl rfl
  · exact advance (t := 30) from_nineteen rfl rfl
  exact via covered18_30 allQ18E30 rfl rfl

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last

namespace Erdos151
open ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last

variable {V : Type} [Fintype V] {A : SimpleGraph V} {S : Finset V}

theorem Thin.floor128 (h : Thin A S 8) (n : S.card = 34) : 256 ≤ mass A S :=
  h.bound128 n window75

theorem Thin.seven76 (h : Thin A S 8) (n : S.card = 34)
    {v : V} (i : v ∈ S) (d : (neighborsIn A S v).card = 7) :
    152 ≤ mass A (dual A S v) := by
  have := dual_size (G := A) i
  exact h.cut26_at_seven i (by omega) d.ge window75

end Erdos151
