import HasseDispatchCaller
import HasseDispatchLog

/-! The last quotient, the failed sample test and the common
denominator belong to the sweep. Leave only the work *after*
the sweep to the continuation. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
open Arith Reg Probes Replay
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def result (xs : List ℕ) (w : ℕ) :=
  Function.update (before xs w 49) den (enc (w+1) 1)

private theorem order (w k : ℕ) :
    written w k = (((List.range k).reverse.map (fun i => 49-i)).map
      (record (w+1) (fun _ => 1))).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [written,ih,List.range_succ,List.reverse_append]
    rfl

def table (xs : List ℕ) (w : ℕ) :=
  SampleSweep.output (context xs) (w+1) (Reader.kept (fun _ => true) 49) (fun _ => 1)

/-- The caller receives the Lagrange record order, with a common denominator of one. -/
theorem result_eq (xs : List ℕ) (w : ℕ) : result xs w = table xs w := by
  have eq : ((List.range 49).reverse.map (fun i => 49-i)) =
      Reader.kept (fun _ => true) 49 := by decide +kernel
  rw [result,before,order,eq,records_eq]
  rfl

def exitTicks (w : ℕ) := 3*w+7+(1+6*((w+1)+1))

private theorem depart (q : Flow Reg) (xs : List ℕ) (w : ℕ) :
    Trace (asRoutine (stage q)).prog (some (division (loopSite q)).next)
      (wires.embed (saved xs w 48) (output w)) (some (.inr ())) (result xs w) (exitTicks w) := by
  have last := store_record (loopSite q) xs w 48
  have stop : Runs (sweep (branch q)) (before xs w 49) (before xs w 49) 1 := by
    refine Runs.exit (Prod.ext rfl ?_)
    funext x
    cases x <;> rfl
  have one := oneWord_runs (W := pw) (W' := tmp) (A := den)
    (by decide) w (s := before xs w 49) rfl rfl rfl
  exact (last.append (stop.trace (loopSite q).placed)).append
    (one.trace (localSite q).right.right.right.placed)

def reconstructionTicks := 53742248825462111908385802131601414

theorem after_return : reconstructionTicks + exitTicks pad = remaining := by
  decide +kernel

variable {K L : Type} [DecidableEq K] {P : Program K L} {q : Flow Reg}
  {σ : Rename Reg K} {ι : (stage q).Lbl → L} {ε : Unit → L}

theorem close (site : Mounted P σ (asRoutine (stage q)) ι ε)
    (xs : List ℕ) (B : Store K) {initial : Option L} {s : Store K}
    (arrivalTrace : Trace P initial s (some (Sum.elim ι ε (localSite q).beginAt))
      (σ.embed B (maskInput xs pad)) 10774805354764982) :
    let c := caller site xs pad B arrivalTrace
    Trace P (some (c.next ())) (c.wire.embed (c.rest 48) (output pad))
      (some (ε ())) (σ.embed B (table xs pad)) (exitTicks pad) := by
  have path := trace_mount_aux site B (depart q xs pad) rfl
  rw [embed,result_eq] at path
  exact path

theorem leave (site : Mounted P σ (asRoutine (stage q)) ι ε)
    (xs : List ℕ) (B : Store K) {initial : Option L} {s t : Store K}
    (arrivalTrace : Trace P initial s (some (Sum.elim ι ε (localSite q).beginAt))
      (σ.embed B (maskInput xs pad)) 10774805354764982)
    (tail : Trace P (some (ε ())) (σ.embed B (table xs pad)) none t reconstructionTicks) :
    let c := caller site xs pad B arrivalTrace
    Trace P (some (c.next ())) (c.wire.embed (c.rest 48) (output pad)) none t remaining := by
  rw [← after_return]
  exact (close site xs B arrivalTrace).append tail

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
