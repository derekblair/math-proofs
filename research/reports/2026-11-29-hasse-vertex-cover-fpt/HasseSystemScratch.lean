import HasseSystemDet
import HasseOperandPlan

/-! The determinant workspace is disjoint from every suspended frame
and from the partial successor bank. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg CoMoMRecursiveEvaluator CoMoMActualStep HasseVertexCoverFPT
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

theorem High.low {s : Store Reg} {x : Reg} {v : List Bool} (h : High s 40)
    (low : ∀ i, x = work i → i.val < 40) : High (s[x ↦ v]) 40 := by
  intro i hi
  have ne : work i ≠ x := fun e => (Nat.not_lt.mpr hi) (low i e.symm)
  exact (Function.update_of_ne ne _ _).trans (h i hi)

local macro "clear_low" : tactic => `(tactic|
  (repeat' refine High.low ?_ (by intro i he; cases he <;> decide)))

theorem high_of_reach (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool) {w d A m q v}
    (reach : BankReach (BankSeed I j t rest out) w d A m q v) : High v 40 := by
  induction reach with
  | root h =>
    cases h
    unfold marked full countedRoot seededRoot slotState packedRoot
    clear_low
    exact fun _ _ => rfl
  | zero _ _ ih =>
    unfold down suspended
    clear_low
    exact ih
  | scalar _ _ ih =>
    unfold marked tagged down suspended
    clear_low
    exact ih
  | cell _ _ _ _ _ _ ih =>
    unfold cellFrame marked tagged calledSlot slotState counter collected blockFrame parked
      shifted filled scalarStore stored recordStack down suspended
    clear_low
    exact ih

structure Scratch (s : Store Reg) (w l : ℕ) : Prop where
  high : High s 40
  cell : CellScratch s
  width : s pw = unary (w+1)
  level : s (work 37) = unary l
  divisor : s den = []
  saved : s save = []
  src : s source = []
  unit : s one = []
  wide : s base = []
  temp : s aux = []
  spare : s (work 6) = []

theorem visit_scratch {M r w : ℕ} {s : Store Reg} {m : Fin M → ℕ}
    {P : Alphabet (r+1) → ℤ} (D : Fin M → Alphabet (r+1) → ℚ)
    (frame : BankFrame w m P s) (hi : High s 40)
    (F : ℕ → (Alphabet r → ℕ) → Fin M → ℤ) (i t j : ℕ) (k : Fin M) :
    Scratch (visitCell (atLevel (scalarStore s m D P w) (w+1) F i t)
      (w+1) (F (i+1)) j k) w i := by
  have h := frame.afterScalar D
  refine ⟨?_,h.cellScratch.visit _ F i t j k,h.call.width,rfl,(congrFun h.clean den).symm,
    (congrFun h.clean save).symm,(congrFun h.clean source).symm,(congrFun h.clean one).symm,
    (congrFun h.clean base).symm,h.call.scratch,h.six⟩
  unfold visitCell pendingBlock visiting nextPrefix atLevel scalarStore stored recordStack
    down suspended
  clear_low
  exact hi

end HasseCounting.Stack.SampleSweep.SystemTables
