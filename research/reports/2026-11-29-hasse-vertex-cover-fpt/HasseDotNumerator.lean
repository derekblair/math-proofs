import HasseDotLoop

/-! Link the slot sweep to the final population equation on a positive
frame. No address certificate, matrix or multiplicity is supplied at run time. -/
namespace HasseCounting.Stack.SampleSweep
open Reg Arith CoMoMRecursiveEvaluator CoMoMActualStep CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

variable {M r w h t : ℕ} {D : Fin M → Alphabet (r+1) → ℚ} {m : Fin M → ℕ}
  {P : Alphabet (r+1) → ℤ} {s : Store Reg}

theorem BankFrame.dotInputs (frame : BankFrame w m P s) (data : SampleData h t w D s)
    (l : ℕ) :
    let F := levelCell D m (subTarget P)
    let v := atLevel (scalarStore s m D P w) (w+1) F l 0
    Dot.Inputs v w h t r m (F l 0) := by
  intro F v
  have b0 := frame.afterScalar D
  have c0 := b0.cellScratch
  have clean : CellScratch v :=
    ⟨c0.left,c0.right,c0.out,c0.factor,c0.saved,c0.result,c0.quo,c0.temp,c0.dest⟩
  have ports : Dot.Workspace v w :=
    ⟨b0.call.width,clean.clear,(congrFun b0.clean base).symm,(congrFun b0.clean one).symm,
      b0.call.temp,b0.call.scratch,b0.six,b0.seven,b0.eight,
      b0.sweep.scratch 12 (by decide) (by decide),b0.sweep.scratch 13 (by decide) (by decide),
      b0.sweep.scratch 14 (by decide) (by decide),b0.sweep.scratch 15 (by decide) (by decide),
      b0.sweep.scratch 16 (by decide) (by decide),b0.sweep.scratch 17 (by decide) (by decide)⟩
  refine ⟨ports,b0.sweep.count,data.coreSize,data.pointWord,b0.slots,?_,
    (congrFun b0.clean source).symm,(congrFun b0.clean den).symm,(congrFun b0.clean save).symm⟩
  obtain ⟨old,eq⟩ := data.suffix
  change ∃ tail, levelBits (w+1) (F l) ++ s (work 25) = cellWords (w+1) (List.ofFn (F l 0) ++ tail)
  rw [eq]
  exact level_origin _ _ _

/-- The final population equation uses the origin of level l.
The time depends on the slot vector and column number alone at fixed
core size and width. -/
def ExactDot (program : Flow Reg) (ticks w l : ℕ) (D : Fin M → Alphabet (r+1) → ℚ)
    (m : Fin M → ℕ) (P : Alphabet (r+1) → ℤ) (s : Store Reg) (zeta : Fin M → ℤ) : Prop :=
  let F := levelCell D m (subTarget P)
  let v := atLevel (scalarStore s m D P w) (w+1) F l 0
  let x := fun q : Unknown (Alphabet r) (Fin M) => F l q.2.val q.1
  let num := FrameSolve.dot m zeta x ⟨0,by simp [deg]⟩
  Runs program v (Function.update v a (enc (w+1) num)) ticks

theorem dotNumerator_exact (frame : BankFrame w m P s) (data : SampleData h t w D s)
    (hm : M ≤ 2*h+2) (l : ℕ) (zeta : Fin M → ℤ)
    (hz : ∀ k, D k (active (Alphabet r)) = zeta k) :
    ExactDot Dot.program (Dot.ticks w h r m) w l D m P s zeta := by
  let F := levelCell D m (subTarget P)
  let x := fun q : Unknown (Alphabet r) (Fin M) => F l q.2.val q.1
  have eq : FrameSolve.dot m zeta x ⟨0,by simp [deg]⟩ =
      ∑ k, Dot.value h t r m (F l 0) k := by
    unfold FrameSolve.dot
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [data.activeColumn hz]
    rfl
  have run := Dot.program_exact (frame.dotInputs data l) hm frame.sweep.bound frame.nine frame.call.result
  rw [← eq] at run
  exact run

theorem dotNumerator_runs (frame : BankFrame w m P s) (data : SampleData h t w D s)
    (hm : M ≤ 2*h+2) (l : ℕ) (zeta : Fin M → ℤ)
    (hz : ∀ k, D k (active (Alphabet r)) = zeta k) :
    DotNumerator Dot.program (Dot.cost w h M r (List.ofFn m).sum) w l D m P s zeta := by
  have run := dotNumerator_exact frame data hm l zeta hz
  unfold ExactDot at run
  exact Runs.le run (Dot.ticks_le w h r m)

end HasseCounting.Stack.SampleSweep
