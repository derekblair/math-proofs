import HasseDiscardBank
import HasseActiveDivide
import HasseLevelSolver

/-! The final division leaves a result on total. The cleanup only uses
the width, the two dimensions and the fixed sweep registers. -/
namespace HasseCounting.Stack.SampleSweep
open Reg Arith CoMoMRecursiveEvaluator CoMoMActualStep CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r w n R B : ℕ} {D : Fin M → Alphabet (r+1) → ℚ}
  {m : Fin M → ℕ} {p : Alphabet (r+1) →₀ ℤ} {s : Store Reg}

def releaseLevel : Flow Reg :=
  .seq (dropAll (work 37)) (.seq (bankSweep discardBlock) (discardWord (work 24)))

def releaseCost (M r W l : ℕ) :=
  l+1 + (sweepTime M r (discardCost M W) + (W*(1+1)+W+2))

def releaseTicks (M r W l : ℕ) :=
  l+1 + (bankTicks M r (fun _ => discardCost M W) + (W*(1+1)+W+2))

theorem releaseTicks_le (M r W l : ℕ) : releaseTicks M r W l ≤ releaseCost M r W l :=
  Nat.add_le_add le_rfl (Nat.add_le_add (bankTicks_le fun _ _ _ => le_rfl) le_rfl)

theorem releaseLevel_exact (f : ℕ → (Alphabet r → ℕ) → Fin M → ℤ) (l : ℕ) (x y : ℤ)
    (h : SweepReady M r s) (hw : s pw = unary (w+1)) (ht : s tmp = [])
    (h36 : s (work 36) = []) (h37 : s (work 37) = []) :
    Runs releaseLevel
      (answerWord (atLevel (stored s false w x) (w+1) f l 0) w y)
      (answerWord s w y) (releaseTicks M r (w+1) l) := by
  let v := answerWord s w y
  let u := stored v false w x
  let z := answerWord (atLevel (stored s false w x) (w+1) f l 0) w y
  have ready : SweepReady M r u := by
    refine ⟨h.empty,h.bound,h.count,?_⟩
    intro i lo hi
    have ne : i ≠ 24 := by omega
    simp [u,v,stored,recordStack,answerWord,ne,h.scratch i lo hi]
  have pop := dropAll_eq (A := work 37) (unary l) (s := z) rfl
  rw [length_unary] at pop
  have eq : z[work 37 ↦ []] = u[work 25 ↦ levelBits (w+1) (f l) ++ u (work 25)] := by
    funext q
    by_cases a : q = work 37
    · subst q; exact h37.symm
    by_cases b : q = work 36
    · subst q; exact h36.symm
    by_cases c : q = work 25
    · subst q; rfl
    by_cases d : q = work 24
    · subst q; rfl
    simp [z,u,v,answerWord,atLevel,stored,recordStack,Function.update_apply,a,b,c,d]
  rw [eq] at pop
  exact pop.seq ((discardBank_exact (f l) ready hw ht).seq
    (discardScalar_exact (s := v) x hw ht))

theorem releaseLevel_runs (f : ℕ → (Alphabet r → ℕ) → Fin M → ℤ) (l : ℕ) (x y : ℤ)
    (h : SweepReady M r s) (hw : s pw = unary (w+1)) (ht : s tmp = [])
    (h36 : s (work 36) = []) (h37 : s (work 37) = []) :
    RunsLE releaseLevel
      (answerWord (atLevel (stored s false w x) (w+1) f l 0) w y)
      (answerWord s w y) (releaseCost M r (w+1) l) :=
  (releaseLevel_exact f l x y h hw ht h36 h37).le (releaseTicks_le _ _ _ _)

def closeLevel (dot : Flow Reg) := Flow.seq dot (.seq finishCell releaseLevel)

/-- It suffices to generate the offset-zero dot product and the active
target. Division, unwinding both record stacks and returning are fixed. -/
theorem closeLevel_exact (h : Ready R B n (r+1) D m p) (l : ℕ)
    (hp : p (active (Alphabet r)) = ↑(l+1 : ℕ))
    (zeta : Fin M → ℤ) (hz : ∀ k, D k (active (Alphabet r)) = zeta k)
    (hw : bitBudget R B n + n ≤ w) (layout : BankFrame w m (⇑p) s)
    (h36 : s (work 36) = []) (h37 : s (work 37) = []) (dot : Flow Reg) (cost : ℕ) :
    let N := subTarget (⇑p)
    let F := levelCell D m N
    let x := fun u : Unknown (Alphabet r) (Fin M) => F l u.2.val u.1
    let num := FrameSolve.dot m zeta x ⟨0,by simp [deg]⟩
    let v := atLevel (scalarStore s m D p w) (w+1) F l 0
    Runs dot v (v[a ↦ enc (w+1) num][b ↦ enc (w+1) (l+1 : ℤ)]) cost →
    Runs (closeLevel dot) v (answerWord (down s w p) w (Exec.point (r+1) D m p).num)
      (cost + (finishCellTicks w false false + releaseTicks M r (w+1) l)) := by
  intro N F x num v run
  have scratch : CellScratch v := by
    have clean := layout.clean
    exact ⟨layout.call.left,(congrFun clean b).symm,layout.call.out,
      (congrFun clean d).symm,layout.call.saved,(congrFun clean f).symm,
      (congrFun clean g).symm,layout.call.temp,layout.call.result⟩
  have div := activeDivide_exact h l hp zeta hz hw v scratch
  have back := releaseLevel_exact F l (Exec.point r (inactiveD D) m N).num
    (Exec.point (r+1) D m p).num layout.descend.sweep layout.call.width layout.call.temp h36 h37
  exact run.seq (div.seq back)

theorem closeLevel_runs (h : Ready R B n (r+1) D m p) (l : ℕ)
    (hp : p (active (Alphabet r)) = ↑(l+1 : ℕ))
    (zeta : Fin M → ℤ) (hz : ∀ k, D k (active (Alphabet r)) = zeta k)
    (hw : bitBudget R B n + n ≤ w) (layout : BankFrame w m (⇑p) s)
    (h36 : s (work 36) = []) (h37 : s (work 37) = []) (dot : Flow Reg) (cost : ℕ) :
    let N := subTarget (⇑p)
    let F := levelCell D m N
    let x := fun u : Unknown (Alphabet r) (Fin M) => F l u.2.val u.1
    let num := FrameSolve.dot m zeta x ⟨0,by simp [deg]⟩
    let v := atLevel (scalarStore s m D p w) (w+1) F l 0
    RunsLE dot v (v[a ↦ enc (w+1) num][b ↦ enc (w+1) (l+1 : ℤ)]) cost →
    RunsLE (closeLevel dot) v (answerWord (down s w p) w (Exec.point (r+1) D m p).num)
      (cost + (finishCellCost w + releaseCost M r (w+1) l)) := by
  intro N F x num v run
  obtain ⟨ticks,le,trace⟩ := run
  exact (closeLevel_exact h l hp zeta hz hw layout h36 h37 dot ticks trace).le
    (Nat.add_le_add le (Nat.add_le_add (finishCellTicks_le _ _ _) (releaseTicks_le _ _ _ _)))

end HasseCounting.Stack.SampleSweep
