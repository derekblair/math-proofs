import HassePairedEntry

/-! The executable writer and its uniform cost on a reachable frame.
The two integer columns are recovered from the sample and its numbering.
No choice of a matrix or a record program is an input to this result. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMActualStep
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

namespace SystemTables

/-- Run this flow directly in the stack simulator. -/
def pairedFlow : Flow Reg :=
  emitPair (withIndices readBoth ordinaryWord) (withIndices readRight scaledWord)

/-- Complete both determinants and the exact division for a single cell. -/
def pairedCell : Flow Reg :=
  .seq (.seq (produce pairedFlow) finish) finishCell

/-- Start with the level-zero bank and return the answer to the suspended caller. -/
def pairedFinish : Flow Reg :=
  finishLevels prepareLevels pairedCell (closeLevel (.seq Dot.program (copyActive .b)))

theorem RecordsAtCell.mono {M r w l a b : ℕ} {D : Fin M → Alphabet (r+1) → ℚ}
    {m : Fin M → ℕ} {P : Alphabet (r+1) → ℤ} {s : Store Reg}
    {d : Fin M → Alphabet r → ℤ} {zeta : Fin M → ℤ} {flow : Flow Reg}
    (run : RecordsAtCell flow a w l D m P s d zeta) (le : a ≤ b) :
    RecordsAtCell flow b w l D m P s d zeta := by
  unfold RecordsAtCell
  dsimp only
  intro i left hit j hj ok k
  obtain ⟨n,rows,cols,A,B,valid,step⟩ := run i left hit j hj ok k
  refine ⟨n,rows,cols,A,B,valid,?_⟩
  intro p hp q hq c e xs ys
  exact (step p hp q hq c e xs ys).mono le

end SystemTables

theorem pairedFlow_eq : pairedRecords.entry = SystemTables.pairedFlow := rfl

/-- Both decoders, the shifted sum, the two arithmetic branches, marking
and both writes fit this exponent, even with live table suffixes. -/
theorem pairedRecords_degree : pairedRecords.budget.degree = 6 := rfl

theorem pairedRecords_prim : Nat.Primrec pairedRecords.budget.factor :=
  pairedRecords.budget.prim

theorem pairedFlow_runs (I : Input) (k : ℕ) (hk : hasCoverAtMost I k)
    (j : ℕ) (hj : j < Loop.rounds I) (hv : Loop.valid I j = true)
    (ho : Points.order I j ≠ List.nil) (t : ℕ) (ht : t ∈ Reader.retained I)
    (rest : List ℕ) (out : List Bool) {r D m P s}
    (reach : BankReach (BankSeed I j t rest out) (width I - 1) (r+1) D m P s)
    (l : ℕ) (hp : P (active (Alphabet r)) = ↑(l+1 : ℕ)) :
    let h := (Exec.core I).length
    SystemTables.RecordsAtCell SystemTables.pairedFlow
      (pairedRecords.budget.factor k * (I.n+1)^6)
      (width I - 1) l D m P s
      (fun u v => sampleEntry h t u.val (Exec.number r v).val)
      (fun u => sampleEntry h t u.val r) := by
  intro h
  have data := sampleData_of_reach I j t rest out reach
  have bound := pairedRecords.budget.bound I k hk
  rw [pairedRecords_degree] at bound
  rw [← pairedFlow_eq]
  exact SystemTables.RecordsAtCell.mono
    (pairedRecords.run I j hj hv ho t ht rest out r D m P s reach l hp
      (fun u v => sampleEntry h t u.val (Exec.number r v).val)
      (fun u => sampleEntry h t u.val r)
      (fun u v => data.columns u (.inl v)) (fun u => data.columns u (active (Alphabet r)))) bound

/-- Traversal, determinants and the final dot product do not raise the
degree of one record. A positive frame visits at most n levels. -/
theorem pairedLevels_degree :
    pairedRecords.tables.cells.operands.levels.budget.degree = 7 :=
  operandBudget_degree pairedRecords.tables.cells.operands.budget rfl

theorem pairedLevels_prim :
    Nat.Primrec pairedRecords.tables.cells.operands.levels.budget.factor :=
  pairedRecords.tables.cells.operands.levels.budget.prim

/-- A complete positive frame, including the zero-iteration case. The final
store restores both older banks and keeps the active word for the caller. -/
theorem pairedFinish_runs (I : Input) (k : ℕ) (hk : hasCoverAtMost I k)
    (j : ℕ) (hj : j < Loop.rounds I) (hv : Loop.valid I j = true)
    (ho : Points.order I j ≠ List.nil) (t : ℕ) (ht : t ∈ Reader.retained I)
    (rest : List ℕ) (out : List Bool) {r D m P s}
    (reach : BankReach (BankSeed I j t rest out) (width I - 1) (r+1) D m P s)
    (pos : 0 < P (active (Alphabet r))) :
    let w := width I - 1
    RunsLE SystemTables.pairedFinish
      (filled (scalarStore s m D P w) m (inactiveD D) (subTarget P) w
        ((HasseFixedCoreCount.bound (Points.order I j)+1)^r))
      (answerWord (down s w P) w (Exec.point (r+1) D m P).num)
      (pairedRecords.tables.cells.operands.levels.budget.factor k * (I.n+1)^7) := by
  intro w
  have plan := pairedRecords.tables.cells.operands.levels.plan I j hj hv ho t ht rest out r D m P s reach pos
  have bound := pairedRecords.tables.cells.operands.levels.budget.bound I k hk
  rw [pairedLevels_degree] at bound
  exact plan.trace.mono bound

/-- Executable projections of the solver. In particular the simulator can
start before the scalar descent and recursive bank construction. -/
def pairedRecursive : Flow Reg :=
  recursive (handlers (bankHandlers SystemTables.pairedFinish))

def pairedSample : Flow Reg :=
  dispatch (.seq initSlots (.seq rootCount (.seq (withActive (routed pairedRecursive)) releaseRoot)))

def pairedSweep : Flow Reg := fromMask pairedSample

noncomputable def pairedPrograms : Programs := pairedRecords.seeded.complete.complete.programs

theorem pairedSample_eq : pairedPrograms.solve = pairedSample := rfl

theorem pairedPrograms_prim : Nat.Primrec pairedPrograms.multiplier := pairedPrograms.prim

/-- The two-slot branch and the recursive solver both have degree seven. -/
theorem pairedPrograms_degree : pairedPrograms.degree = 7 := by
  let d := pairedRecords.tables.cells.operands.levels.budget.degree
  change max 3 (max 7 (max 7 (max 7 (max 7 (max 3 d))))) = 7
  have hd : d = 7 := pairedLevels_degree
  rw [hd]
  <;> rfl

/-- Any retained point, including the empty-core branch, with arbitrary
samples and completed records left on their respective stacks. -/
theorem pairedSample_runs (I : Input) (k : ℕ) (hk : hasCoverAtMost I k)
    (j : ℕ) (hj : j < Loop.rounds I) (hv : Loop.valid I j = true) :
    Kernel pairedSample (context I j) (width I) (Reader.retained I).length
      (Reader.retained I) (numerator I j) (pairedPrograms.multiplier k * (I.n+1)^7) := by
  have bound : pairedPrograms.solveTime I ≤
      pairedPrograms.multiplier k * (I.n+1)^pairedPrograms.degree :=
    (Nat.le_add_left _ _).trans (pairedPrograms.bound I k hk)
  rw [pairedPrograms_degree] at bound
  rw [← pairedSample_eq]
  intro t ht rest out
  exact (pairedPrograms.point I j hj hv t ht rest out).mono bound

theorem pairedSweep_prim : Nat.Primrec (factor pairedPrograms.multiplier) :=
  factor_primitive pairedPrograms_prim

/-- The reader, all recursive sample calls, and the common denominator.
The records are in the order consumed by interpolation. -/
theorem pairedSweep_runs (I : Input) (k : ℕ) (hk : hasCoverAtMost I k)
    (j : ℕ) (hj : j < Loop.rounds I) (hv : Loop.valid I j = true) :
    RunsLE pairedSweep
      (masked (context I j) (width I) (limit I)
        (Reader.gridBit (Points.order I j) (Fintype.card (Vertex I))))
      (output (context I j) (width I) (Reader.retained I) (numerator I j))
      (factor pairedPrograms.multiplier k * (I.n+1)^8) :=
  (round_runs I j _ pairedSample (pairedSample_runs I k hk j hj hv)).mono
    (round_bound I hk pairedPrograms.multiplier 7 _ le_rfl)

/-- Mount the solver on the same stacks from which Lagrange reads.
Separating the width builder lets small simulations preload that stack. -/
def pairedReconstruction (builder : Flow Reg) : Flow Bus :=
  .seq (mounted builder pairedSample) (Lagrange.lagrangeFlow lag (.work .wd) (.work .out))

/-- A full interpolation round on the controller's stacks. The grid
and width builders run before any calls to the retained-sample kernel. -/
def pairedInterpolation : Flow Bus :=
  .seq (Layout.gridOf layout) (pairedReconstruction prepare)

theorem pairedInterpolation_eq :
    Flow.seq (Layout.gridOf layout) (Points.pointOf (stage pairedPrograms)).flow =
      pairedInterpolation := rfl

theorem pairedInterpolation_prim :
    Nat.Primrec (fun k => Points.gridFactor k + pointFactor pairedPrograms k) :=
  plus Points.gridFactor_primitive (pointFactor_prim pairedPrograms)

/-- Start with the census and output word length. No mask, pair width
or list of points is supplied. Only the output stack changes. -/
theorem pairedInterpolation_runs (I : Input) (k : ℕ) (hk : hasCoverAtMost I k)
    (j : ℕ) (hj : j < Loop.rounds I) (hv : Loop.valid I j = true)
    (B : Store Bus) (hb : ∀ x ∈ scratch, B x = []) (ho : B (.work .out) = []) :
    RunsLE pairedInterpolation (rest I j B)
      (Function.update (rest I j B) (.work .out)
        (enc (Points.interpWidth I.n) (Cons.interpNat (Points.order I j))))
      ((Points.gridFactor k + pointFactor pairedPrograms k) * (I.n+1)^8) := by
  have bound := pointCost_labels pairedPrograms I k hk
  rw [pairedPrograms_degree] at bound
  rw [← pairedInterpolation_eq, Nat.add_mul]
  exact (Points.interpOf_runs (Points.pointOf (stage pairedPrograms)) loop_inj I j hj hv B hb ho).mono
    (Nat.add_le_add (raise (Points.gridOfCost_labels I hk) (Nat.succ_pos _) (show 3 ≤ 8 by decide)) bound)

theorem pairedEvaluation_degree : pairedEvaluation.exponent = 4 := by
  change evaluationDegree pairedPrograms.degree = 4
  rw [pairedPrograms_degree]
  <;> rfl

/-- One binary-stack machine, including the header, output and halt,
with no supplied program, cover, samples or matrix witnesses. -/
theorem countingTime_four : BooleanTime 4 := by
  have run := programTime pairedPrograms
  rw [pairedPrograms_degree] at run
  exact run

/-- The previous degree-five claim follows with the same multiplier. -/
theorem countingTime : BooleanTime 5 := countingTime_four.mono (by decide)

/-- The corresponding statement in the label count of the paper, with
the same input format, binary alphabets and canonical output word. -/
theorem countingTime_labels :
    ∃ M : Turing.TM2ComputableAux Bool Bool, (∀ i, Nonempty (M.tm.Γ i ≃ Bool)) ∧
      ∃ f : ℕ → ℕ, Nat.Primrec f ∧
        ∀ (I : Input) (k : ℕ), hasCoverAtMost I k →
          Nonempty (Turing.TM2OutputsInTime M.tm ((encodeInput I).map M.inputAlphabet.symm)
            (some ((encodeCount (HasseVertexCoverFPT.count I)).map M.outputAlphabet.symm))
            (f k * (I.n+1)^8)) := by
  obtain ⟨M,alph,f,prim,run⟩ := countingTime_four
  refine ⟨M,alph,(fun k => f k * 2^4),HasseCounting.times prim (Nat.Primrec.const (2^4)),?_⟩
  intro I k hk
  obtain ⟨⟨out,le⟩⟩ := run I k hk
  refine ⟨⟨out,le.trans ?_⟩⟩
  have size : (encodeInput I).length+1 ≤ 2*(I.n+1)^2 := by
    rw [input_length]
    nlinarith
  calc
    _ ≤ f k * (2*(I.n+1)^2)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)
    _ = _ := by ring

theorem finiteCountingFPT : FiniteAlphabetFPT := countingTime_four.finite

end HasseCounting.Stack.SampleSweep
