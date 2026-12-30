import HasseDispatchPlacement

/-! The single empty tuple causes one interpolation call. Account for
its preparation and the short return path with the metered flows. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
open HasseVertexCoverFPT Replay
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

private def empty : Input :=
  ⟨0,fun _ _ => false,fun _ => rfl,fun {i} => Fin.elim0 i⟩

private def ready (bit : Bool) : Store Bus
  | .work .wd => unary 2
  | .work .acc => [bit,false]
  | _ => []

local macro "bus_ext" : tactic => `(tactic| (
  funext x
  cases x with
  | work v =>
    cases v with
    | loop i => cases i <;> rfl
    | reg u => cases u <;> rfl
    | _ => rfl
  | _ => rfl))

private theorem pre :
    Runs (.seq (Points.interpWidthFlow loop layout (.work .wd))
      (Arith.zeroWord (.work .wd) (.work .spare) (.work .acc)))
      (slots [] [] [] []) (ready false) 15 := by
  have a := Points.interpWidthFlow_exact mount 0 (s := slots [] [] [] []) rfl rfl rfl rfl rfl
  have b := Arith.zeroWord_runs (W := Port.work Private.wd) (W' := .work .spare)
    (A := .work .acc) (by decide) 2
    (s := Function.update (slots [] [] [] []) (.work .wd) (unary 2)) rfl rfl
  exact (a.seq b).congr (by bus_ext) rfl

private theorem front : Runs (Loop.frontFlow loop) (ready false) (ready false) 19 := by
  have hs : Loop.Encoded loop empty (ready false) := by
    refine ⟨rfl,rfl,?_⟩
    intro x _
    cases x <;> rfl
  have run := (Loop.front_metered loop_inj hs).run
  refine run.congr (by bus_ext) ?_
  simp only [Loop.frontTicks, Cover.coverTicks, Cover.scanTicks, Cover.listTicks,
    show empty.n = 0 from rfl, Finset.range_zero, Finset.sum_empty]
  rfl

private theorem census :
    Runs (Census.censusFlow (loop ∘ Loop.cenReg)) (ready false) seed 24 := by
  have hs : Loop.Ready loop empty [] (ready false) := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro x _
    cases x <;> rfl
  have run := (Census.censusFlow_metered (loop ∘ Loop.cenReg)
    (loop_inj.comp Loop.cenReg_injective) (by simp) rfl List.nodup_nil hs.census rfl rfl rfl).run
  refine run.congr (by bus_ext) ?_
  simp only [Census.censusTicks, show empty.n = 0 from rfl, Finset.range_zero, Finset.sum_empty]
  rfl

private theorem peek {k : Bus} {s : Store Bus} {p : Flow Bus} (h : s k = []) :
    Runs (.loop (peekCode k) p) s s 1 := by
  refine Runs.exit ?_
  simp [peekCode,execute,h]

/-- The delimiter, preparation, greedy cover and setup, four tests,
and the census take 1 + 15 + 19 + 4 + 24 transitions. -/
theorem header (q : Flow Reg) :
    Trace (program q) (some .header) (store (Replay.initial Private [false]))
      (some (call q).beginAt) seed 63 := by
  let root := Site.body (body q) (first q)
  let sweep := root.right.left.right.left
  let trial := sweep.loopBody.left
  have split := split_header (first q) (body q).body 0 [] []
  have setup := (split.append (pre.trace root.left.placed)).append
    (front.trace root.right.left.left.placed)
  have go : execute (Odometer.running (loop .F)) (ready false) = (some true,ready false) := by
    simp [Odometer.running,execute,show ready false (loop .F) = [] from rfl]
  have enter := sweep.repeatStep go
  have a := (peek (k := loop .word) (s := ready false) rfl).trace trial.left.left.placed
  have b := (peek (k := loop .P) (s := ready false) rfl).trace trial.left.right.placed
  have ok := trial.right.left.takeYes (Layout.emptyCode_unary
    (A := loop .Bad) (s := ready false) (n := 0) rfl)
  rw [initial_eq]
  exact ((((setup.append enter).append a).append b).append ok).append
    (census.trace trial.right.left.yes.left.placed)

open Reg

private def returned := Function.update seed (Port.work Private.out) (enc 2 1)
private def counted := Function.update seed (Port.work Private.acc) (enc 2 1)

private theorem clear : unit.Clear returned := by
  intro x hx
  simp only [unit,Arith.Wiring.list,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem weight :
    Runs (Arith.factorialsFlow unit (loop .census) (slot z) (.work .wd)
      (slot tmp) (slot aux) (slot save) (slot one) (slot point) (.work .out)
      (slot base) (slot Reg.total)) returned returned 47 := by
  have run := Arith.factorialsFlow_runs unit (A := loop .census) (X := slot z)
    (W := .work .wd) (W' := slot tmp) (N := slot aux) (N' := slot save)
    (One := slot one) (C := slot point) (P := .work .out) (T := slot base) (T' := slot Reg.total)
    (by decide) 1 [0] 1 (s := returned)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl clear rfl rfl
  exact run.congr (Function.update_eq_self _ _) rfl

private theorem add :
    Runs (Cons.addToFlow unit (.work .out) (.work .acc) (slot tmp)) returned counted 24 := by
  have run := Cons.addToFlow_runs unit (X := .work .out) (C := .work .acc) (T := slot tmp)
    (by decide) 2 0 1 (s := returned) rfl rfl clear rfl
  exact run.congr (by bus_ext) rfl

private theorem blank (k : Bus) (h : ready true k = []) :
    Runs (dropAll k) (ready true) (ready true) 1 :=
  (dropAll_eq [] h).congr (Function.update_eq_self_iff.mpr h.symm) rfl

private def flagged := Function.update (ready true) (loop .F) [true]

private theorem wrap_tuple :
    Runs (Odometer.decrement (loop .word) (loop .E) (loop .bound) (loop .T) (loop .F))
      (ready true) flagged 4 := by
  have run := Odometer.decrement_exact (D := loop .word) (E := loop .E) (B := loop .bound)
    (T := loop .T) (F := loop .F) (by constructor <;> decide) 0 [] (s := ready true)
    rfl rfl rfl rfl
  exact run.congr (by bus_ext) rfl

private theorem stop {p : Flow Bus} :
    Runs (.loop (Odometer.running (loop .F)) p) flagged (ready true) 1 := by
  refine Runs.exit (Prod.ext rfl ?_)
  change Function.update flagged (loop .F) [] = _
  rw [flagged,Function.update_idem]
  exact Function.update_eq_self _ _

private theorem ports :
    Runs (.seq (dropAll (Port.work Private.wd)) (.seq (dropAll (loop .table))
      (.seq (dropAll (loop .width)) (moveAll (.work .acc) .value))))
      (ready true) (slots [] [] [false,true] []) 8 := by
  let s := Function.update (ready true) (Port.work Private.wd) []
  have a := dropAll_eq (A := Port.work Private.wd) [true,true] (s := ready true) rfl
  have b (k : Bus) (h : s k = []) : Runs (dropAll k) s s 1 :=
    (dropAll_eq [] h).congr (Function.update_eq_self_iff.mpr h.symm) rfl
  have c := moveAll_runs (A := Port.work Private.acc) (B := .value) (by decide) s
  exact (a.seq ((b (loop .table) rfl).seq ((b (loop .width) rfl).seq c))).congr (by bus_ext) rfl

/-- The factorial is 0! and addition changes the accumulator from zero
to one. Consume the end marker of the only tuple, clear scratch and
trim the leading false bit before the final successful copy and halt. -/
theorem readout (q : Flow Reg) :
    Trace (program q) (some (call q).next) (Function.update seed (.work .out) (enc 2 1))
      none (slots [] [] [] [true]) 94 := by
  let root := Site.body (body q) (first q)
  let sweep := root.right.left.right.left
  let trial := sweep.loopBody.left
  let valid := trial.right.left.yes
  let round := valid.right.left
  have consume : Runs (dropAll (loop .census)) counted (ready true) 2 :=
    (dropAll_eq (A := loop .census) [false] (s := counted) rfl).congr (by bus_ext) rfl
  have result := (weight.trace round.left.right.placed).append (add.trace round.right.placed)
  have release := (consume.trace valid.right.right.placed).append
    ((blank (loop .Bad) rfl).trace trial.right.right.placed)
  have exit := (wrap_tuple.trace sweep.loopBody.right.placed).append (stop.trace sweep.placed)
  have clean := ((blank (loop .core) rfl).seq ((blank (loop .word) rfl).seq
    ((blank (loop .bound) rfl).seq (blank (loop .size) rfl)))).trace root.right.left.right.right.placed
  have finish := (clean.append (ports.trace root.right.right.placed)).append
    (Stack.emit (first q) (body q).body 1 1)
  exact ((result.append release).append exit).append finish

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
