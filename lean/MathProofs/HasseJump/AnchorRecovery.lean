import MathProofs.HasseJump.AnchorReports

/-! # All work from the unary packet through the final quotient -/

namespace HasseJump.AnchorOrder.Batch
open HasseTreedepth Param Clique.Slots.Syntax

def parameters (x : Batch) : Arithmetic.Data :=
  (x.1,x.2.2.1,x.2.2.2.2.map fun e => e.2.2)

noncomputable def solve (x : Batch) :=
  Arithmetic.reconstruct (parameters x,reports x)

variable {M : CostModel}

theorem pts_parameters : PTS M parameters := by
  have items : PTS M fun x : Batch => x.2.2.2.2 := PTS.snd.snd'.snd'.snd'
  have sizes : PTS M fun l : List Item => l.map fun e => e.2.2 :=
    PTS.map' PTS.snd.snd'
  exact PTS.fst.pair (PTS.snd.snd'.fst'.pair (items.comp sizes))

/-- The input need not be a valid network for the time bound. Validity
enters only in identifying the result with a clique count. -/
theorem solve_time (h : FPTComputable M fours countFour) :
    ∃ f, (∃ t, M.Runs solve t ∧ PolyIn t (allowance f)) ∧
      PolyIn (fun x => (solve x).size) (allowance f) := by
  obtain ⟨f,short⟩ := reports_time h
  have data : Within M (allowance f) parameters :=
    Within.of_pts pts_parameters fun _ => Nat.le_add_right _ _
  have input := data.pair short
  obtain ⟨u,prep,pu⟩ := input.1
  obtain ⟨⟨v,finish,pv⟩,bits⟩ := Arithmetic.reconstruct_time (M := M)
  let args := fun x => (parameters x,reports x)
  have execute := M.comp prep finish
  exact ⟨f,⟨_,execute,pu.add (PolyIn.comp (f := args) pv input.2)⟩,
    PolyIn.comp (f := args) bits input.2⟩

theorem solve_by_anchors (h : FPTComputable M fours countFour) :
    FPTComputable M anchorCounting solve := by
  obtain ⟨_,⟨t,run,time⟩,_⟩ := solve_time h
  exact ⟨t,run,anchor_bound time⟩

theorem solve_fpt (h : FPTComputable M fours countFour) :
    FPTComputable M counting solve := by
  obtain ⟨_,⟨t,run,time⟩,_⟩ := solve_time h
  exact ⟨t,run,to_fpt time⟩

end HasseJump.AnchorOrder.Batch
