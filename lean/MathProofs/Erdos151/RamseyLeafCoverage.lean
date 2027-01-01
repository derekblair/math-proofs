import MathProofs.Erdos151.RamseyLeafCore
import MathProofs.Erdos151.RamseyLeafExtend40G0
import MathProofs.Erdos151.RamseyLeafExtend40G1
import MathProofs.Erdos151.RamseyLeafExtend41G0
import MathProofs.Erdos151.RamseyLeafExtend41G1
import MathProofs.Erdos151.RamseyLeafExtend41G2
import MathProofs.Erdos151.RamseyLeafExtend42G0
import MathProofs.Erdos151.RamseyLeafExtend42G1
import MathProofs.Erdos151.RamseyLeafRowsLayouts

/-! The cap-five order bound gives the minimum degree at order
twenty-two. A vertex attaining four leaves one of seven cores. -/
open Finset
namespace Erdos151.MarkSums.TripleBlocks
open ActiveCuts.RowMasks.CutSearch

theorem leaf_coverage : LeafCoverage := by
  intro A H x h n i d
  have thin := h.away i
  have size : (dual A H x).card = 17 := by
    have := dual_size (G := A) i
    omega
  obtain ⟨c,count⟩ := mass_even A (dual A H x)
  have options : c = 38 ∨ c = 39 ∨ c = 40 ∨ c = 41 ∨ c = 42 := by
    have lo := (edge_bounds 5 (by decide) thin).2
    rw [size,show edgeFloor 5 17 = 38 by decide] at lo
    have hi := sum_le_sum (s := dual A H x) fun _ m => thin.deg m
    rw [sum_const,smul_eq_mul,size] at hi
    change mass A (dual A H x) ≤ 17 * 5 at hi
    omega
  rcases options with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨_,mem,_⟩ := known17_38 thin size count
    exact (List.not_mem_nil mem).elim
  · obtain ⟨_,mem,_⟩ := known17_39 thin size count
    exact (List.not_mem_nil mem).elim
  · refine number_leaf h n i d (known17_40 thin size count) ?_
    intro g mem
    simp only [group17_40,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact leaf40_0_records
    exact leaf40_1_records
  · refine number_leaf h n i d (known17_41 thin size count) ?_
    intro g mem
    simp only [group17_41,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact leaf41_0_records
    · exact leaf41_1_records
    exact leaf41_2_records
  refine number_leaf h n i d (known17_42 thin size count) ?_
  intro g mem
  simp only [group17_42,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact leaf42_0_records
  exact leaf42_1_records

theorem no_leaf_rows : NoLeafRows := no_leaf_rows_of_coverage leaf_coverage

end Erdos151.MarkSums.TripleBlocks
