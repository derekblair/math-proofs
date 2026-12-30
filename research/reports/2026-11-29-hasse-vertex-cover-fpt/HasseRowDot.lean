import HasseDotOffset
import HasseDotNumerator
import HasseRecordBuild

/-! Once an entry program has parked the outer cell's tuple and
decoded a row offset, the same sum serves both kinds of equation. -/
namespace HasseCounting.Stack.SampleSweep
open Reg Arith Odometer CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMActualStep
  HasseVertexCoverFPT
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

theorem rankFree (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool) {w d A m q v}
    (reach : BankReach (BankSeed I j t rest out) w d A m q v) : v (work 31) = [] := by
  induction reach with
  | root h => cases h; rfl
  | zero _ _ ih => exact ih
  | scalar _ _ ih => exact ih
  | cell _ _ _ _ _ _ ih => exact ih

namespace SystemTables

variable {M r w h t : ℕ} {s : Store Reg} {D : Fin M → Alphabet (r+1) → ℚ}
  {P : Alphabet (r+1) → ℤ} {m : Fin M → ℕ}

theorem rowDotFramed_exact (frame : BankFrame w m P s) (data : SampleData h t w D s)
    (hi : High s 40) (hr : s (work 31) = []) (hm : M ≤ 2*h+2)
    (zeta : Fin M → ℤ) (hz : ∀ k, D k (active (Alphabet r)) = zeta k)
    (i left j : ℕ) (k : Fin M) (p q : ℕ) (c d xs ys : List Bool)
    (tag ds : List Bool) (u : OffsetLE (Alphabet r) (Fintype.card (Fin M))) :
    let F := levelCell D m (subTarget P)
    let x := fun v : Unknown (Alphabet r) (Fin M) => F i v.2.val v.1
    let cell := visitCell (atLevel (scalarStore s m D P w) (w+1) F i left) (w+1) (F (i+1)) j k
    let z := place cell p q c d xs ys
    let v := (parked (z[work 3 ↦ []]) (tuple M r j))[work 55 ↦ tag][work 54 ↦ ds]
    Runs Dot.atOffset (visiting v (digitsOf u.val))
      (v[a ↦ enc (w+1) (FrameSolve.dot m zeta x u)]) (Dot.atOffsetTicks w h m u.val) := by
  intro F x cell z v
  have baseInput := frame.dotInputs data i
  have b0 := frame.afterScalar D
  have b1 := b0.cellScratch
  have scratch : CellScratch v := ⟨b1.left,b1.right,b1.out,b1.factor,b1.saved,
    b1.result,b1.quo,b1.temp,b1.dest⟩
  have port := baseInput.ports
  have workSpace : Dot.Workspace v w := ⟨port.width,scratch.clear,port.wide,port.unit,
    port.temp,port.spare,port.six,port.seven,port.eight,port.x,port.divisor,
    port.quotient,port.parity,port.count,port.half⟩
  have input : Dot.Inputs v w h t r m (F i 0) := ⟨workSpace,baseInput.column,
    data.coreSize,data.pointWord,frame.slots,baseInput.bank,baseInput.src,
    baseInput.divisor,baseInput.saved⟩
  have ready : SweepReady M r v := by
    refine ⟨rfl,frame.sweep.bound,b0.sweep.count,?_⟩
    intro a lo up
    have cases' : a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl <;> exact frame.sweep.scratch _ lo up
  obtain ⟨old,eq⟩ := data.suffix
  have bank : v (work 25) = levelBits (w+1) (F i) ++ cellWords (w+1) old :=
    congrArg (levelBits (w+1) (F i) ++ ·) eq
  have run := Dot.atOffset_exact (F i) old input hm bank ready frame.nine scratch.dest hr
    (hi 46 (by decide)) (hi 47 (by decide)) (hi 48 (by decide)) u.val (by simpa using u.property)
  have sum : FrameSolve.dot m zeta x u = ∑ k, Dot.value h t r m (F i u.val) k := by
    unfold FrameSolve.dot
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [data.activeColumn hz]
    rfl
  rw [sum]
  exact run

theorem rowDotFramed_runs (frame : BankFrame w m P s) (data : SampleData h t w D s)
    (hi : High s 40) (hr : s (work 31) = []) (hm : M ≤ 2*h+2)
    (zeta : Fin M → ℤ) (hz : ∀ k, D k (active (Alphabet r)) = zeta k)
    (i left j : ℕ) (k : Fin M) (p q : ℕ) (c d xs ys : List Bool)
    (tag ds : List Bool) (u : OffsetLE (Alphabet r) (Fintype.card (Fin M))) :
    let F := levelCell D m (subTarget P)
    let x := fun v : Unknown (Alphabet r) (Fin M) => F i v.2.val v.1
    let cell := visitCell (atLevel (scalarStore s m D P w) (w+1) F i left) (w+1) (F (i+1)) j k
    let z := place cell p q c d xs ys
    let v := (parked (z[work 3 ↦ []]) (tuple M r j))[work 55 ↦ tag][work 54 ↦ ds]
    RunsLE Dot.atOffset (visiting v (digitsOf u.val))
      (v[a ↦ enc (w+1) (FrameSolve.dot m zeta x u)]) (Dot.offsetCost w h M r (List.ofFn m).sum) :=
  (rowDotFramed_exact frame data hi hr hm zeta hz i left j k p q c d xs ys tag ds u).le
    (Dot.atOffsetTicks_le w h m u.val (by simpa using u.property))

theorem rowDot_runs (frame : BankFrame w m P s) (data : SampleData h t w D s)
    (hi : High s 40) (hr : s (work 31) = []) (hm : M ≤ 2*h+2)
    (zeta : Fin M → ℤ) (hz : ∀ k, D k (active (Alphabet r)) = zeta k)
    (i left j : ℕ) (k : Fin M) (p q : ℕ) (c d xs ys : List Bool)
    (u : OffsetLE (Alphabet r) (Fintype.card (Fin M))) :
    let F := levelCell D m (subTarget P)
    let x := fun v : Unknown (Alphabet r) (Fin M) => F i v.2.val v.1
    let cell := visitCell (atLevel (scalarStore s m D P w) (w+1) F i left) (w+1) (F (i+1)) j k
    let z := place cell p q c d xs ys
    let v := parked (z[work 3 ↦ []]) (tuple M r j)
    RunsLE Dot.atOffset (visiting v (digitsOf u.val))
      (v[a ↦ enc (w+1) (FrameSolve.dot m zeta x u)]) (Dot.offsetCost w h M r (List.ofFn m).sum) := by
  intro F x cell z v
  have run := rowDotFramed_runs frame data hi hr hm zeta hz i left j k p q c d xs ys
    (v (work 55)) (v (work 54)) u
  change RunsLE Dot.atOffset
    (visiting (v[work 55 ↦ v (work 55)][work 54 ↦ v (work 54)]) (digitsOf u.val))
    ((v[work 55 ↦ v (work 55)][work 54 ↦ v (work 54)])[a ↦ enc (w+1) (FrameSolve.dot m zeta x u)])
    (Dot.offsetCost w h M r (List.ofFn m).sum) at run
  rw [Function.update_eq_self,Function.update_eq_self] at run
  exact run

end SystemTables
end HasseCounting.Stack.SampleSweep
