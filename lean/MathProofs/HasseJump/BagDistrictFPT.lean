import MathProofs.HasseJump.BagDistrictWriter
import MathProofs.HasseJump.BagActiveFPT

/-! # Arbitrary width factors for the local table

Every fixed width admits polynomial time, even without a restriction on
components. For one degree across widths the precise output criterion
is a bound on the component power with one degree across widths.
-/

namespace HasseJump.Frontier.Exact.District
open HasseTreedepth Param
open Transfer.Traversal (universeIndex)
open HasseJump.Clique.Verifier.PacketDepth (list_depth machine)
open Active (OnFamily)

variable {A : Poset → Prop}

private theorem verticesBound (A : Poset → Prop) : OnFamily A (fun P => P.code.N) :=
  ⟨fun _ => 1,1,fun _ _ => by simp⟩

theorem scale_bound (h : OnFamily A demand) : OnFamily A scale := by
  have width : OnFamily A (fun P => Q (universeIndex (treewidth (HasseAdj P.code.rel)))) :=
    ⟨fun w => Q (universeIndex w),0,fun _ _ => by simp⟩
  have cost : PolyIn (fun P : Poset => (Blocks.largest P+1)^
      (5*(treewidth (HasseAdj P.code.rel)+1)+1)) demand :=
    (power_poly (u := demand) PolyIn.self 6).mono lift_power
  exact (width.add (h.poly cost)).add (verticesBound A)

theorem demand_of_output (h : Power.FPTOn treeModel A finalTable) : OnFamily A demand := by
  obtain ⟨τ,run,time⟩ := h
  obtain ⟨a,c,depth⟩ := machine run
  have bound : OnFamily A τ := time
  have affine : PolyIn (fun P => a + c*(τ P+1)) τ :=
    (PolyIn.const a).add ((PolyIn.const c).mul (PolyIn.self.add (PolyIn.const 1)))
  have width : OnFamily A Power.base :=
    ⟨fun w => (w+2)^(w+1),0,fun _ _ => by simp [Power.base]⟩
  have space := ((verticesBound A).poly polyIn_csize_posets).add (bound.poly affine)
  obtain ⟨g,e,le⟩ := space.add width
  refine ⟨g,e,fun P hp => ?_⟩
  have len := (list_depth (finalTable P)).trans (depth P)
  rw [Nat.add_assoc] at len
  exact (final_wide P).trans ((Nat.add_le_add_right len _).trans (le P hp))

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

theorem slices_poly (M : CostModel) (A : Poset → Prop) :
    Power.SlicePoly M A finalTable := by
  intro w
  apply writer_of_fits M
  unfold Fits
  refine ⟨1,w+1,fun x => ?_⟩
  have n : x.val.code.N ≤ Power.scale x := Nat.le_add_left _ _
  have m : Blocks.largest x.val ≤ x.val.code.N := by
    apply (Blocks.largest_le_iff x.val _).mpr
    intro i
    simpa only [Fintype.card_fin] using Finset.card_le_univ (Blocks.group x.val i)
  change demand x.val ≤ 1 * (Power.scale x + 1)^(w+1)
  rw [one_mul,demand,x.property.2]
  exact Nat.pow_le_pow_left (Nat.succ_le_succ (m.trans n)) _

end HasseJump.Frontier.Exact.District
