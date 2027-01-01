import MathProofs.Erdos151.RamseyCover74
import MathProofs.Erdos151.RamseyTwoCuts74

/-! Raising the floor of a 26-vertex cut from 74 to 75 removes
the entire 126-edge case, independently of marks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open ActiveCuts.RowMasks.CutSearch.PackedCuts.Local

variable {V : Type} [Fintype V] {A : SimpleGraph V} {S : Finset V} {v : V}

theorem Thin.cut26_at_six (h : Thin A S 8) (i : v ∈ S)
    (q : (dual A S v).card = 26) (d : 6 ≤ (neighborsIn A S v).card) :
    150 ≤ mass A (dual A S v) := by
  have low := h.cut26_at_five i q (by omega)
  obtain ⟨_,even⟩ := mass_even A (dual A S v)
  by_contra! small
  obtain ⟨g,u,f,r⟩ := window74 (h.away i) q (by omega)
  change ActiveCuts.RowMasks.spokeCheck 7 6 g = true at u
  exact (not_lt_of_ge d) (r.spoke_bound h i u)

theorem Thin.bound127 (h : Thin A S 8) (n : S.card = 34) : 254 ≤ mass A S := by
  have low := h.bound126 n
  obtain ⟨_,even⟩ := mass_even A S
  by_contra! small
  have two := h.two_cuts74 n (by omega)
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < (S.filter (cut74 A S)).card by omega)
  obtain ⟨i,cut⟩ := mem_filter.mp m
  unfold cut74 at cut
  obtain ⟨d,c⟩ := cut
  have := dual_size (G := A) i
  have := h.cut26_at_six i (by omega) (by omega)
  omega

end Erdos151
