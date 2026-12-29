import MathProofs.Erdos151.RamseyCuts127
import MathProofs.Erdos151.RamseyJointCuts

/-! A 75-edge cut on 26 vertices would have to admit seven
compatible rows. At 127 edges the line of slope ten requires
at least twelve such cuts. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open ActiveCuts.RowMasks.CutSearch.PackedCuts.Local

variable {V : Type} [Fintype V] {A : SimpleGraph V} {S : Finset V} {v : V}

theorem Thin.cut26_at_seven (h : Thin A S 8) (i : v ∈ S)
    (q : (dual A S v).card = 26) (d : 7 ≤ (neighborsIn A S v).card)
    (cover : Cover V 7 26 75 Next.NoSeven) :
    152 ≤ mass A (dual A S v) := by
  have low := h.cut26_at_six i q (by omega)
  obtain ⟨_,even⟩ := mass_even A (dual A S v)
  by_contra! small
  obtain ⟨g,u,f,r⟩ := cover (h.away i) q (by omega)
  change ActiveCuts.RowMasks.spokeCheck 7 7 g = true at u
  exact (not_lt_of_ge d) (r.spoke_bound h i u)

theorem Thin.bound128 (h : Thin A S 8) (n : S.card = 34)
    (cover : Cover V 7 26 75 Next.NoSeven) : 256 ≤ mass A S := by
  have low := h.bound127 n
  obtain ⟨_,even⟩ := mass_even A S
  by_contra! small
  have many := (h.cuts127 n (by omega)).1
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < (S.filter (cut75 A S)).card by omega)
  obtain ⟨i,cut⟩ := mem_filter.mp m
  unfold cut75 at cut
  obtain ⟨d,c⟩ := cut
  have := dual_size (G := A) i
  have := h.cut26_at_seven i (by omega) (by omega) cover
  omega

end Erdos151
