import HasseSampleDivide
import HasseLevelCount
import HasseCloseLevel

/-! Two local operand traces are sufficient for the entire positive
continuation. Neither trace has a recursive or a loop postcondition. -/
namespace HasseCounting.Stack.SampleSweep
open Reg Arith CoMoMRecursiveEvaluator CoMoMActualStep CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r R B n w u : ℕ} {D : Fin M → Alphabet (r+1) → ℚ}
  {m : Fin M → ℕ} {p : Alphabet (r+1) →₀ ℤ} {s : Store Reg}

def LevelFree (s : Store Reg) : Prop :=
  s (work 26) = [] ∧ s (work 34) = [] ∧ s (work 35) = [] ∧
    s (work 36) = [] ∧ s (work 37) = []

theorem BankReach.free {seed : FrameInv (Fin M)}
    (root : ∀ d A l q v, seed d A l q v → LevelFree v)
    {d A l q v} (reach : BankReach seed w d A l q v) : LevelFree v := by
  induction reach with
  | root h => exact root _ _ _ _ _ h
  | zero _ _ ih => exact ih
  | scalar _ _ ih => exact ih
  | cell _ _ _ _ _ _ ih => exact ih

theorem BankFrame.cellScratch {P : Alphabet r → ℤ} (h : BankFrame w m P s) : CellScratch s :=
  ⟨h.call.left,(congrFun h.clean b).symm,h.call.out,(congrFun h.clean d).symm,
    h.call.saved,(congrFun h.clean f).symm,(congrFun h.clean g).symm,h.call.temp,h.call.result⟩

theorem CellScratch.visit (h : CellScratch s) (W : ℕ)
    (F : ℕ → (Alphabet r → ℕ) → Fin M → ℤ) (i t j : ℕ) (k : Fin M) :
    CellScratch (visitCell (atLevel s W F i t) W (F (i+1)) j k) :=
  ⟨h.left,h.right,h.out,h.factor,h.saved,h.result,h.quo,h.temp,h.dest⟩

def CellAssembly (program : Flow Reg) (cost w l : ℕ) (D : Fin M → Alphabet (r+1) → ℚ)
    (m : Fin M → ℕ) (P : Alphabet (r+1) → ℤ) (s : Store Reg)
    (coeff : Fin M → Alphabet r → ℤ) (zeta : Fin M → ℤ) : Prop :=
  let N := subTarget P
  let F := levelCell D m N
  let v := scalarStore s m D P w
  ∀ i t, i+t+1 = l → ∀ j < (M+1)^r, ∀ ok : deg (roundOffset M r j) ≤ M, ∀ k : Fin M,
    let a := roundOffset M r j
    let idx : Unknown (Alphabet r) (Fin M) := (k,⟨a,by simpa [a] using ok⟩)
    let x := fun q : Unknown (Alphabet r) (Fin M) => F i q.2.val q.1
    let z := visitCell (atLevel v (w+1) F i t) (w+1) (F (i+1)) j k
    ∃ row, RunsLE program z (orderedInputs row z (w+1) i idx m coeff zeta N x) cost

def DotNumerator (program : Flow Reg) (cost w l : ℕ) (D : Fin M → Alphabet (r+1) → ℚ)
    (m : Fin M → ℕ) (P : Alphabet (r+1) → ℤ) (s : Store Reg) (zeta : Fin M → ℤ) : Prop :=
  let F := levelCell D m (subTarget P)
  let v := atLevel (scalarStore s m D P w) (w+1) F l 0
  let x := fun q : Unknown (Alphabet r) (Fin M) => F l q.2.val q.1
  let num := FrameSolve.dot m zeta x ⟨0,by simp [deg]⟩
  RunsLE program v (v[a ↦ enc (w+1) num]) cost

def operandCost (M r w l c : ℕ) :=
  prepareLevelCost w l + (l * levelCost M r (w+1) (c + finishCellCost w) + 1 +
    (c + (7*w+13) + (finishCellCost w + releaseCost M r (w+1) l)))

theorem operandPlan (h : Ready R B n (r+1) D m p) (hk : Fintype.card (Fin M) ≤ B)
    (room : SampleWidth R B n w u) (layout : BankFrame w m (⇑p) s) (free : LevelFree s)
    (l : ℕ) (hp : p (active (Alphabet r)) = ↑(l+1 : ℕ))
    (coeff : Fin M → Alphabet r → ℤ) (zeta : Fin M → ℤ)
    (hd : ∀ k j, D k (.inl j) = coeff k j) (hz : ∀ k, D k (active (Alphabet r)) = zeta k)
    {assemble dot : Flow Reg} {cost budget : ℕ}
    (cells : CellAssembly assemble cost w l D m p s coeff zeta)
    (last : DotNumerator dot cost w l D m p s zeta)
    (le : operandCost M r w l cost ≤ budget) :
    LevelPlan prepareLevels (.seq assemble finishCell) (closeLevel (.seq dot (copyActive b))) w D m p s budget := by
  let v := scalarStore s m D p w
  let F := levelCell D m (subTarget (⇑p))
  have shape : BankFrame w m (subTarget (⇑p)) v := layout.afterScalar D
  obtain ⟨empty,counter,spare,left,done⟩ := free
  have emit : EmitReady v M (w+1) :=
    ⟨shape.sweep.bound,counter,spare,shape.call.width,shape.call.temp,
      shape.call.scratch,shape.call.result⟩
  have hl := h.limit (active (Alphabet r))
  rw [hp,Int.toNat_natCast] at hl
  have hw : bitBudget R B n + n ≤ w := (Nat.le_add_right _ _).trans room.room
  constructor
  refine ⟨v,l,prepareLevelCost w l,cost + finishCellCost w,
    cost + (7*w+13) + (finishCellCost w + releaseCost M r (w+1) l),hp,le,shape.sweep,emit,empty,?_,?_,?_⟩
  · let t := filled v m (inactiveD D) (subTarget (⇑p)) w ((M+1)^r)
    have top : t (work 20) = enc (w+1) (↑(l+1:ℕ)) ++ s (work 20) := by
      rw [← hp] <;> rfl
    have small : (l:ℤ) < 2^w := by
      have e := (layout.range (active (Alphabet r))).2
      omega
    exact prepareLevels_runs l _ top small shape.call.width
      (shape.fill (inactiveD D) ((M+1)^r)).cellScratch shape.call.scratch
      (congrFun shape.clean one).symm left done
  · intro i t hit j hj ok k
    let idx : Unknown (Alphabet r) (Fin M) := (k,⟨roundOffset M r j,by simpa using ok⟩)
    let z := visitCell (atLevel v (w+1) F i t) (w+1) (F (i+1)) j k
    obtain ⟨row,run⟩ := cells i t hit j hj ok k
    exact run.seq (orderedDivide_runs row room h hk i (by omega)
      idx coeff zeta hd hz z (shape.cellScratch.visit _ F i t j k))
  · have eq : Exec.point (r+1) D m p =
        Exec.base D m l (Exec.read (Exec.run D m (subTarget (⇑p))
          (Exec.point r (inactiveD D)) l)) ⟨0,by simp [deg]⟩ := by
      have pos : 0 ≤ p (active (Alphabet r)) := by omega
      rw [Exec.point,if_pos pos,hp,Int.toNat_natCast] <;> rfl
    let x := fun q : Unknown (Alphabet r) (Fin M) => F l q.2.val q.1
    let num := FrameSolve.dot m zeta x ⟨0,by simp [deg]⟩
    let z := (atLevel v (w+1) F l 0)[a ↦ enc (w+1) num]
    have top : z (work 20) = enc (w+1) (l+1 : ℤ) ++ s (work 20) := by
      change enc (w+1) (p (active (Alphabet r))) ++ s (work 20) = _
      rw [hp,Nat.cast_add,Nat.cast_one]
    have load := copyActive_runs (s := z) (X := b) (.inr rfl) (l+1) _ top
      layout.call.width layout.call.temp layout.call.scratch layout.cellScratch.right
    have run := closeLevel_runs h l hp zeta hz hw layout left done
      (.seq dot (copyActive b)) (cost + (7*w+13)) (last.seq (load.le le_rfl))
    rw [eq] at run
    exact thenLoop_of_run run

end HasseCounting.Stack.SampleSweep
