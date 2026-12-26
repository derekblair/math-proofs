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
      (pairedRecords.budget.factor k * ((encodeInput I).length+1)^6)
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
      (pairedRecords.tables.cells.operands.levels.budget.factor k * ((encodeInput I).length+1)^7) := by
  intro w
  have plan := pairedRecords.tables.cells.operands.levels.plan I j hj hv ho t ht rest out r D m P s reach pos
  have bound := pairedRecords.tables.cells.operands.levels.budget.bound I k hk
  rw [pairedLevels_degree] at bound
  exact plan.trace.mono bound

/-- The other branches and sample preparation already allow degree nine. -/
theorem pairedPrograms_degree :
    pairedRecords.seeded.complete.complete.programs.degree = 9 := by
  let d := pairedRecords.tables.cells.operands.levels.budget.degree
  change max 3 (max 9 (max 9 (max 9 (max 9 (max 3 d))))) = 9
  have hd : d = 7 := pairedLevels_degree
  rw [hd]
  <;> rfl

theorem pairedEvaluation_degree : pairedEvaluation.exponent = 10 := by
  change max 5 (pairedRecords.seeded.complete.complete.programs.degree + 1) = 10
  rw [pairedPrograms_degree]
  <;> rfl

/-- One binary-stack machine, including the header, output and halt,
with no supplied program, cover, samples or matrix witnesses. -/
theorem countingTime : BooleanTime 10 := by
  have run := programTime pairedRecords.seeded.complete.complete.programs
  rw [pairedPrograms_degree] at run
  exact run

theorem finiteCountingFPT : FiniteAlphabetFPT := countingTime.finite

end HasseCounting.Stack.SampleSweep
