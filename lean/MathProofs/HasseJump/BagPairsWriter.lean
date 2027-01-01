import MathProofs.HasseJump.BagPairsBank

/-! # The power test and full output on a family

A uniform degree for the test exists exactly when the tree machine
can write all the cells in the given width allowance. One minimizing
tape can be much smaller than the table.
-/

namespace HasseJump.Frontier.Exact.Pairs
open HasseTreedepth Param
open HasseJump.Clique.Verifier.PacketDepth (list_depth machine)

open Transfer.Traversal (universeIndex)
open Active (OnFamily)

variable {A : Poset → Prop}

theorem fits_of_writer (cost : Power.Affordable treeModel A finalTable) : Fits A := by
  obtain ⟨t,run,time⟩ := cost
  obtain ⟨a,c,depth⟩ := machine run
  let X := {P : Poset // A P}
  have n : PolyIn (fun x : X => x.val.code.N) Power.scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have input := PolyIn.comp (f := fun x : X => x.val) polyIn_csize_posets n
  have output := (input.add (PolyIn.const a)).add
    ((PolyIn.const c).mul (time.add (PolyIn.const 1)))
  unfold Fits
  exact output.mono fun x =>
    (final_wide x.val).trans ((list_depth (finalTable x.val)).trans (depth x.val))

theorem writer_of_fits (M : CostModel) (h : Fits A) :
    Power.Affordable M A finalTable := by
  obtain ⟨t,run,time⟩ := final_time M
  let X := {P : Poset // A P}
  have n : PolyIn (fun x : X => x.val.code.N) Power.scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  unfold Fits at h
  exact ⟨t,run,PolyIn.comp (f := fun x : X => x.val) time (((District.width_poly A).add h).add n)⟩

theorem writer_iff (A : Poset → Prop) :
    Power.Affordable treeModel A finalTable ↔ Fits A :=
  ⟨fits_of_writer,writer_of_fits treeModel⟩

private theorem verticesBound (A : Poset → Prop) : OnFamily A (fun P => P.code.N) :=
  ⟨fun _ => 1,1,fun _ _ => by simp⟩

theorem scale_bound (h : OnFamily A demand) : OnFamily A scale := by
  have width : OnFamily A (fun P => Q (universeIndex (treewidth (HasseAdj P.code.rel)))) :=
    ⟨fun w => Q (universeIndex w),0,fun _ _ => by simp⟩
  exact (width.add h).add (verticesBound A)

theorem demand_of_output (h : Power.FPTOn treeModel A finalTable) : OnFamily A demand := by
  obtain ⟨τ,run,time⟩ := h
  obtain ⟨a,c,depth⟩ := machine run
  have bound : OnFamily A τ := time
  have affine : PolyIn (fun P => a + c*(τ P+1)) τ :=
    (PolyIn.const a).add ((PolyIn.const c).mul (PolyIn.self.add (PolyIn.const 1)))
  obtain ⟨g,e,le⟩ := ((verticesBound A).poly polyIn_csize_posets).add (bound.poly affine)
  refine ⟨g,e,fun P hp => ?_⟩
  have len := (list_depth (finalTable P)).trans (depth P)
  rw [Nat.add_assoc] at len
  exact (final_wide P).trans (len.trans (le P hp))

theorem output_of_demand (M : CostModel) (h : OnFamily A demand) :
    Power.FPTOn M A finalTable := by
  obtain ⟨τ,run,time⟩ := final_time M
  exact ⟨τ,run,(scale_bound h).poly time⟩

theorem fpt_iff (A : Poset → Prop) :
    Power.FPTOn treeModel A finalTable ↔ OnFamily A demand :=
  ⟨demand_of_output,output_of_demand treeModel⟩

theorem joint_of_demand (M : CostModel) (h : OnFamily A demand) :
    ∃ t, M.Runs automaticJoint t ∧ OnFamily A t := by
  obtain ⟨t,run,cost⟩ := automaticJoint_time M
  exact ⟨t,run,(scale_bound h).poly cost⟩

end HasseJump.Frontier.Exact.Pairs
