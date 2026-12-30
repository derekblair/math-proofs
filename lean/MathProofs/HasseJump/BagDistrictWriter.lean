import MathProofs.HasseJump.BagDistrictBank

/-! # The power test and full output on a family

A uniform degree for the test exists exactly when the tree machine
can write all the cells in the given width allowance. One minimizing
tape can be much smaller than the table.
-/

namespace HasseJump.Frontier.Exact.District
open HasseTreedepth Param
open Transfer.Traversal (jumpProblem)
open HasseJump.Clique.Verifier.PacketDepth (list_depth machine)

variable {A : Poset → Prop}

theorem fits_of_writer (cost : Power.Affordable treeModel A finalTable) : Fits A := by
  obtain ⟨t,run,time⟩ := cost
  obtain ⟨a,c,depth⟩ := machine run
  let X := {P : Poset // A P}
  have n : PolyIn (fun x : X => x.val.code.N) Power.scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have b : PolyIn (fun x : X => Power.base x.val) Power.scale :=
    PolyIn.self.mono fun x => Nat.le_add_right (Power.base x.val) x.val.code.N
  have input := PolyIn.comp (f := fun x : X => x.val) polyIn_csize_posets n
  have output := (input.add (PolyIn.const a)).add
    ((PolyIn.const c).mul (time.add (PolyIn.const 1)))
  unfold Fits
  refine (output.add b).mono fun x => ?_
  exact (final_wide x.val).trans
    (Nat.add_le_add_right ((list_depth (finalTable x.val)).trans (depth x.val)) _)

theorem writer_of_fits (M : CostModel) (h : Fits A) :
    Power.Affordable M A finalTable := by
  obtain ⟨t,run,time⟩ := final_time M
  let X := {P : Poset // A P}
  have n : PolyIn (fun x : X => x.val.code.N) Power.scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  unfold Fits at h
  have m : PolyIn (fun x : X => (Blocks.largest x.val+1)^
      (5*(treewidth (HasseAdj x.val.code.rel)+1)+1)) Power.scale :=
    (power_poly h 6).mono fun x => lift_power x.val
  exact ⟨t,run,PolyIn.comp (f := fun x : X => x.val) time (((width_poly A).add m).add n)⟩

theorem writer_iff (A : Poset → Prop) :
    Power.Affordable treeModel A finalTable ↔ Fits A :=
  ⟨fits_of_writer,writer_of_fits treeModel⟩

theorem exact_of_writer (M : CostModel) (K : ℕ)
    (h : Power.Affordable treeModel A finalTable) :
    ∃ d, FPTComputable M jumpProblem (guarded K d) ∧
      ∀ P, A P → (guarded K d P).2.2.1 = treewidth (HasseAdj P.code.rel) := by
  obtain ⟨d,all⟩ := active_of_fits (fits_of_writer h)
  refine ⟨d,fpt_guarded M K d,fun P hp => ?_⟩
  rw [guarded_eq,all P hp]
  exact (automaticJoint_spec P).2.2.2.1

end HasseJump.Frontier.Exact.District
