import MathProofs.HasseJump.ExpressionAssemblyFPT
import MathProofs.HasseJump.PacketDepth

/-! # When can the tree machine write the full component directory?

The reverse implication below is specific to writing the explicit list
of keys. The assembled expression itself can be much smaller.
-/

namespace HasseJump.Clique.Search.Parts
open HasseTreedepth Param Slots.Syntax
open Verifier.PacketDepth (list_depth machine)

theorem directory_wide (d : Bool) (p : Poset) : demand d p ≤ (directory d p).length := by
  apply maxList_le
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  refine le_trans ?_ (work_le_length d p (List.mem_range.mp hi))
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

def Writer (M : CostModel) (d : Bool) (A : Poset → Prop) :=
  ∃ t, M.Runs (directory d) t ∧ ByPalette d A t

variable {d : Bool} {A : Poset → Prop}

theorem demand_of_writer (h : Writer treeModel d A) : ByPalette d A (demand d) := by
  obtain ⟨t,run,time⟩ := h
  obtain ⟨a,c,depth⟩ := machine run
  have affine : PolyIn (fun p => a + c * (t p+1)) t :=
    (PolyIn.const a).add ((PolyIn.const c).mul (PolyIn.self.add (PolyIn.const 1)))
  obtain ⟨g,e,le⟩ := ((vertices_bound d A).poly polyIn_csize_posets).add (time.poly affine)
  refine ⟨g,e,fun p hp => ?_⟩
  have b := (list_depth (directory d p)).trans (depth p)
  rw [Nat.add_assoc] at b
  exact (directory_wide d p).trans (b.trans (le p hp))

theorem writer_of_demand (M : CostModel) (h : ByPalette d A (demand d)) : Writer M d A := by
  obtain ⟨t,run,time⟩ := (directory_time M d).1
  exact ⟨t,run,(budget_bound h).poly time⟩

theorem writer_iff (d : Bool) (A : Poset → Prop) :
    Writer treeModel d A ↔ ByPalette d A (demand d) :=
  ⟨demand_of_writer,writer_of_demand treeModel⟩

theorem assemble_of_writer (M : CostModel) (h : Writer treeModel d A) :
    ∃ t, M.Runs (assemble d) t ∧ ByPalette d A (fun p => t p + csize (assemble d p)) :=
  run_of_demand (demand_of_writer h) (assemble_time M d)

end HasseJump.Clique.Search.Parts
