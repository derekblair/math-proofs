import MathProofs.HasseJump.ExpressionSaturateRows
import MathProofs.HasseJump.ExpressionSaturateForest

/-! # The explicit directory criterion after skipping certified pieces -/

namespace HasseJump.Clique.Search.Saturated.Local
open HasseTreedepth Param
open Verifier.PacketDepth (list_depth machine)
open Parts (ByPalette chain)

def Writer (M : CostModel) (d : Bool) (A : Poset → Prop) :=
  ∃ t, M.Runs (directory d) t ∧ ByPalette d A t

variable {d : Bool} {A : Poset → Prop}

theorem peak_of_writer (h : Writer treeModel d A) : ByPalette d A (peak d) := by
  obtain ⟨t,run,time⟩ := h
  obtain ⟨a,c,depth⟩ := machine run
  have affine : PolyIn (fun p => a + c * (t p+1)) t :=
    (PolyIn.const a).add ((PolyIn.const c).mul (PolyIn.self.add (PolyIn.const 1)))
  obtain ⟨g,e,le⟩ := ((Parts.vertices_bound d A).poly polyIn_csize_posets).add (time.poly affine)
  refine ⟨g,e,fun p hp => ?_⟩
  have b := (list_depth (directory d p)).trans (depth p)
  rw [Nat.add_assoc] at b
  exact (peak_length d p).trans (b.trans (le p hp))

theorem writer_of_peak (M : CostModel) (h : ByPalette d A (peak d)) : Writer M d A := by
  obtain ⟨t,run,time⟩ := (directory_time d M).1
  exact ⟨t,run,(h.add (Parts.vertices_bound d A)).poly time⟩

theorem writer_iff (d : Bool) (A : Poset → Prop) :
    Writer treeModel d A ↔ ByPalette d A (peak d) :=
  ⟨peak_of_writer,writer_of_peak treeModel⟩

theorem of_full (M : CostModel) (h : Parts.Writer treeModel d A) : Writer M d A := by
  obtain ⟨g,e,le⟩ := Parts.demand_of_writer h
  exact writer_of_peak M ⟨g,e,fun p hp => (peak_le d p).trans (le p hp)⟩

theorem strict (d : Bool) :
    Writer treeModel d (fun p => ∃ n, p = chain n) ∧
      ¬ Parts.Writer treeModel d (fun p => ∃ n, p = chain n) := by
  refine ⟨writer_of_peak _ ⟨fun _ => 1,0,?_⟩,Parts.no_chain_writer d⟩
  rintro _ ⟨n,rfl⟩
  simpa only [pow_zero,mul_one] using chain_peak d n

end HasseJump.Clique.Search.Saturated.Local
