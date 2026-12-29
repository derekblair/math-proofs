import MathProofs.Erdos151.RamseyCover75

/-! The only table admitting six pairwise compatible enlarged rows
fails the joint miss test. Thus the edge bound of 76 holds with one
fewer neighbor, including in an order-33 deletion. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Next

set_option maxRecDepth 131072
set_option maxHeartbeats 800000000
set_option Elab.async false

theorem sixTable_empty : survivors sixTable 7 6 42 true = [] := by decide +kernel

theorem sixTable_cost : Costly sixTable 7 6 42 := by
  intro xs mem
  rw [sixTable_empty] at mem
  exact (List.not_mem_nil mem).elim

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Next

noncomputable section
open scoped Classical
namespace Erdos151
open ActiveCuts.RowMasks.CutSearch.PackedCuts.Local

theorem Thin.six76 {V : Type} [Fintype V] {A : SimpleGraph V} {S : Finset V} {v : V}
    (h : Thin A S 8) (i : v ∈ S) (q : (dual A S v).card = 26)
    (d : 6 ≤ (neighborsIn A S v).card) : 152 ≤ mass A (dual A S v) := by
  have low := h.cut26_at_six i q d
  obtain ⟨_,even⟩ := mass_even A (dual A S v)
  by_contra! small
  obtain ⟨g,u,f,r⟩ := Last.window75 (h.away i) q (by omega)
  unfold Next.NoSeven at u
  have upper := r.spoke_bound h i u
  have six : (neighborsIn A S v).card = 6 := by
    have := Next.threshold_le g
    omega
  have len : g.length = 26 := by
    have := (ActiveCuts.RowMasks.CutSearch.PackedCuts.read_layout r).1
    omega
  have eq : g = Next.sixTable := by
    by_contra ne
    rw [Next.threshold,if_pos (And.intro len ne)] at upper
    omega
  subst g
  have := h.mass_split i
  have := h.rowsum_le v
  exact Next.sixTable_cost.exclude h i r six (by omega)

end Erdos151
