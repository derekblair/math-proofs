import HasseOrdinaryTime

/-! Supply both indexed traces for every reachable successor visit,
including the two partially built tables and the parked outer tuple. -/
namespace HasseCounting.Stack.SampleSweep
open Reg Arith Odometer CoMoMRecursiveEvaluator CoMoMActualStep CoMoMSquareSystem
  HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

namespace SystemTables

variable {M r w h t l : ℕ} {D : Fin M → Alphabet (r+1) → ℚ}
  {P : Alphabet (r+1) → ℤ} {m : Fin M → ℕ} {s : Store Reg}

private theorem high_parked (hi : High s 40) (p q : ℕ) (c e xs ys : List Bool) (ds : List ℕ) :
    High (parked ((place s p q c e xs ys)[work 3 ↦ []]) ds) 46 := by
  intro j le
  have a0 : j ≠ 3 := by omega
  have a1 : j ≠ 19 := by omega
  have a2 : j ≠ 40 := by omega
  have a3 : j ≠ 41 := by omega
  have a4 : j ≠ 42 := by omega
  have a5 : j ≠ 43 := by omega
  have a6 : j ≠ 44 := by omega
  have a7 : j ≠ 45 := by omega
  simp [parked,place,a0,a1,a2,a3,a4,a5,a6,a7,hi j (by omega)]

theorem equationFrame_at (frame : BankFrame w m P s) (data : SampleData h t w D s)
    (hi : High s 40) (cp : CellPorts s)
    (i left j : ℕ) (k : Fin M) (p q : ℕ) (c e xs ys : List Bool) :
    let F := levelCell D m (subTarget P)
    let cell := visitCell (atLevel (scalarStore s m D P w) (w+1) F i left) (w+1) (F (i+1)) j k
    let v := parked ((place cell p q c e xs ys)[work 3 ↦ []]) (tuple M r j)
    EquationFrame v M r w h t i := by
  intro F cell v
  have port := (frame.dotInputs data i).ports
  have b0 := frame.afterScalar D
  have scratch := visit_scratch D frame hi F i left j k
  have b1 := scratch.cell
  have clear : CellScratch v := ⟨b1.left,b1.right,b1.out,b1.factor,b1.saved,
    b1.result,b1.quo,b1.temp,b1.dest⟩
  have ws : Dot.Workspace v w := ⟨port.width,clear.clear,port.wide,port.unit,port.temp,
    port.spare,port.six,port.seven,port.eight,port.x,port.divisor,port.quotient,
    port.parity,port.count,port.half⟩
  have sweep : SweepReady M r v := by
    refine ⟨rfl,frame.sweep.bound,b0.sweep.count,?_⟩
    intro a lo up
    have cases' : a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl <;> exact frame.sweep.scratch _ lo up
  exact ⟨ws,sweep,⟨cp.idx,cp.count,cp.buf,cp.scratch,cp.rank,cp.left,cp.right⟩,
    high_parked scratch.high p q c e xs ys (tuple M r j),data.coreSize,data.pointWord,
    scratch.level,frame.nine,scratch.src,scratch.saved,scratch.divisor,clear.dest⟩

theorem pairedEntry_runs (frame : BankFrame w m P s) (data : SampleData h t w D s)
    (hi : High s 40) (cp : CellPorts s) (hm : M ≤ 2*h+2)
    (hr : r ≤ types (2*h)) (hs : (List.ofFn m).sum ≤ Dot.sizeCap h) (hl : l ≤ w)
    (d : Fin M → Alphabet r → ℤ) (zeta : Fin M → ℤ)
    (hd : ∀ k j, D k (.inl j) = d k j) (hz : ∀ k, D k (active (Alphabet r)) = zeta k) :
    IndexedAtCell ordinaryWord scaledWord (Dot.factor h*(w+2)^2) (scaledFactor h*(w+2)^2)
      w l D m P s d zeta := by
  have inactive (k : Fin M) (j : Alphabet r) :
      d k j = sampleEntry h t k.val (Exec.number r j).val := by
    apply Int.cast_injective (α := ℚ)
    rw [← hd]
    exact data.columns k (.inl j)
  have mCap : M ≤ Dot.sizeCap h := by unfold Dot.sizeCap; omega
  have rCap : r ≤ Dot.sizeCap h := by unfold Dot.sizeCap; omega
  unfold IndexedAtCell
  dsimp only
  intro i left hit j _ _ k p q c e xs ys
  let F := levelCell D m (subTarget P)
  let cell := visitCell (atLevel (scalarStore s m D P w) (w+1) F i left) (w+1) (F (i+1)) j k
  let v := parked ((place cell p q c e xs ys)[work 3 ↦ []]) (tuple M r j)
  let col := (columnIndex M r).symm p
  let row := (rowIndex M r ((Nat.zero_le _).trans_lt k.isLt)).symm q
  have ports : EquationFrame v M r w h t i :=
    equationFrame_at frame data hi cp i left j k p q c e xs ys
  obtain ⟨old,eq⟩ := data.suffix
  have bank : v (work 25) = levelBits (w+1) (F i) ++ cellWords (w+1) old :=
    congrArg (levelBits (w+1) (F i) ++ ·) eq
  have target : v (work 0) = Child.packed (w+1) r (subTarget P) := (frame.afterScalar D).call.target
  have ordinary := ordinaryWord_runs (m := m) (d := d) ports frame.slots hm inactive col row
  have scaled := scaledWord_runs ports (F i) old bank hm (by omega) (subTarget P) target
    m zeta (data.activeColumn hz) row
  exact ⟨ordinary.mono (ordinary_bound w mCap rCap hs),scaled.mono (scaled_bound w mCap rCap)⟩

end SystemTables

/-- The only runtime inputs to these two flows are the machine stacks.
The level bound and the integer column identities are proof arguments. -/
noncomputable def indexedPrograms : IndexedPrograms where
  entry := SystemTables.ordinaryWord
  rhs := SystemTables.scaledWord
  ordinaryBudget := Dot.budget
  rightBudget := SystemTables.scaledBudget
  run := by
    intro I j _ _ _ t ht rest out r D m P s reach l hp d z hd hz
    have frame := reach.layout (by
      intro dim A k q v seeded
      cases seeded
      exact rootBankFrame I j t rest out)
    have data := sampleData_of_reach I j t rest out reach
    have hi := SystemTables.high_of_reach I j t rest out reach
    have cp := SystemTables.cellPorts_of_reach I j t rest out reach
    let h := (Exec.core I).length
    have hm : HasseFixedCoreCount.bound (Points.order I j) ≤ 2*h+2 := by
      unfold HasseFixedCoreCount.bound
      exact le_of_eq (by rw [show (Points.order I j).length = h from Points.pick_length I j])
    obtain ⟨q,rfl,ready⟩ := sampleFrameReady I j t ht rest out reach
    have hs : (List.ofFn m).sum ≤ Dot.sizeCap h := by
      rw [List.sum_ofFn]
      exact (Nat.le_add_right _ _).trans ready.copies
    have hl := ready.limit (active (Alphabet r))
    rw [hp,Int.toNat_natCast] at hl
    have hw := activeWidth I
    exact SystemTables.pairedEntry_runs (l := l) frame data hi cp hm
      (Nat.le_of_succ_le ready.dim) hs (by omega) d z hd hz

noncomputable def pairedRecords : RecordProgram := indexedPrograms.scalars.records

noncomputable def pairedEvaluation :
    Points.EvalStageBounded Bus loop layout lag (.work .wd) (.work .out) :=
  indexedPrograms.evaluation

/-- Unconditional target in the proposed source. Verification status
is tracked separately in VERIFY-187.md. -/
theorem countingFPT : HasseCoverCountingFPT :=
  headline_of_indexed indexedPrograms

end HasseCounting.Stack.SampleSweep
