import MathProofs.Erdos151.RamseyLeafRowsCheck
import MathProofs.Erdos151.RamseyLeafRowsData

/-! Check the row obstruction at all ten choices of a degree-four
vertex across the six layouts. The layout map need not preserve a root. -/
namespace Erdos151.MarkSums.TripleBlocks

section
set_option maxRecDepth 65536
set_option maxHeartbeats 320000000
set_option Elab.async false

theorem leaf63a_ok : leafCheck leaf63a = true := by decide +kernel
theorem leaf63b_ok : leafCheck leaf63b = true := by decide +kernel
theorem leaf64a_ok : leafCheck leaf64a = true := by decide +kernel
theorem leaf64b_ok : leafCheck leaf64b = true := by decide +kernel
theorem leaf64c_ok : leafCheck leaf64c = true := by decide +kernel
theorem leaf64d_ok : leafCheck leaf64d = true := by decide +kernel

end

theorem leafLayouts_ok {g : List ℕ} (m : g ∈ leafLayouts) : leafCheck g = true := by
  simp only [leafLayouts,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact leaf63a_ok
  · exact leaf63b_ok
  · exact leaf64a_ok
  · exact leaf64b_ok
  · exact leaf64c_ok
  exact leaf64d_ok

theorem no_leaf_rows_of_coverage (coverage : LeafCoverage) : NoLeafRows := by
  intro A H x p
  obtain ⟨g,m,f,r⟩ := coverage p.thin p.order p.center p.degree
  exact p.reject r (leafLayouts_ok m)

end Erdos151.MarkSums.TripleBlocks
