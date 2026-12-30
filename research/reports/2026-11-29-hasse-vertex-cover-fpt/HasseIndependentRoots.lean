import HasseGridClock

/-! A recursive clock can start at an arbitrary retained point.
No preceding calls, return words, pending list or grid count are
needed to construct the store. The full machine still pays for each. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT Reg
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def rootPort : Reg → Bool
  | .tab | .samples | .idx => false
  | _ => true

theorem root_support : rootFlow.onStacks rootPort = true := by
  rfl

def packedTrial (h n : ℕ) (xs : List ℕ) (t : ℕ) :=
  Replay.flowTrial rootFlow (isolatedCells h n (Reader.pairWidth h n) xs t)

def singleTrial (I : Input) (d : Cut) (t : ℕ) :=
  packedTrial (Exec.core I).length I.n (Loop.roundCensus I d.index) t

private def strip (s : Store Reg) := s[tab ↦ []][samples ↦ []][idx ↦ []]

private theorem strip_start (I : Input) (d : Cut) (t : ℕ) (rest : List ℕ) (out : List Bool) :
    Replay.store (isolatedCells (Exec.core I).length I.n (width I)
      (Loop.roundCensus I d.index) t) = strip (countedRoot I d.index t rest out) := by
  rw [← rootCells_eq I d t rest out]
  simp only [isolatedCells, rootCells, sampleCells, loadRoot, Replay.store_write, width]
  funext x
  cases x with
  | work i => simp [strip, Function.update_apply, Replay.store]
  | _ => rfl

private theorem strip_run {s : Store Reg} {v : List Bool} {m : ℕ}
    (run : Runs rootFlow s (s[total ↦ v]) m) :
    Runs rootFlow (strip s) ((strip s)[total ↦ v]) m := by
  have off (x : Reg) (hx : rootPort x = false) := Flow.avoids_of_onStacks hx rootFlow root_support
  have a := (run.frame (off tab rfl) List.nil).1
  have b := (a.frame (off samples rfl) List.nil).1
  have c := (b.frame (off idx rfl) List.nil).1
  refine c.congr ?_ rfl
  funext i
  cases i <;> rfl

theorem single_reaches (I : Input) (d : Cut) (t : ℕ) (ok : AtRoot I d t) :
    Reaches (singleTrial I d t) := by
  have ht := ok.2.2
  rw [nodes, Reader.tableNodes_eq] at ht
  obtain ⟨_, run⟩ := root_run I d ok.1 ok.2.1 t ht List.nil List.nil
  exact reaches_of_cutoff (Replay.flowTrial_cutoff (strip_run run) (strip_start I d t List.nil List.nil))

/-- The proof of reachability is erased. Only h, n, the census and t
are used by the standalone trial. -/
def oneRoot (I : Input) (d : Cut) (t : ℕ) (ok : AtRoot I d t) :=
  let r := (doubling (singleTrial I d t) (single_reaches I d t ok)).result
  (r.1, r.2 total)

theorem measureRoot_eq (I : Input) (d : Cut) (t : ℕ) (ok : AtRoot I d t)
    (rest : List ℕ) (out : List Bool) :
    measureRoot I d t rest out = oneRoot I d t ok := by
  have ht := ok.2.2
  rw [nodes, Reader.tableNodes_eq] at ht
  obtain ⟨_, run⟩ := root_run I d ok.1 ok.2.1 t ht rest out
  have full := (doubling_spec (root_reaches I d t ok rest out)
    (Replay.flowTrial_cutoff run (rootCells_eq I d t rest out))).1
  have short := (doubling_spec (single_reaches I d t ok)
    (Replay.flowTrial_cutoff (strip_run run) (strip_start I d t rest out))).1
  simp only [measureRoot, oneRoot, dite_eq_left ok, full, short, Function.update_self]

def independentTimes (I : Input) (d : Cut) :
    (ts : List ℕ) → (∀ t ∈ ts, AtRoot I d t) → List ℕ
  | [], _ => []
  | t :: ts, ok => (oneRoot I d t (ok t List.mem_cons_self)).1 ::
      independentTimes I d ts (fun u hu => ok u (List.mem_cons_of_mem _ hu))

theorem solveLog_independent (I : Input) (d : Cut) (ts : List ℕ)
    (ok : ∀ t ∈ ts, AtRoot I d t) (out : List Bool) :
    solveLog (measureRoot I d) (width I) ts out = independentTimes I d ts ok := by
  induction ts generalizing out with
  | nil => rfl
  | cons t ts ih =>
    rw [solveLog, independentTimes, measureRoot_eq I d t (ok t List.mem_cons_self)]
    have tail := ih (ok := fun u hu => ok u (List.mem_cons_of_mem _ hu))
      (out := (enc (width I) t ++ (oneRoot I d t (ok t List.mem_cons_self)).2) ++ out)
    exact congrArg (List.cons _) tail

def perOrder (I : Input) (d : Cut) :=
  if h : Valid I d ∧ 0 < (Exec.core I).length then
    (independentTimes I d (nodes I).reverse
      (fun _ ht => ⟨h.1, h.2, List.mem_reverse.mp ht⟩)).sum
  else 0

theorem independent_clock (I : Input) (pos : 0 < (Exec.core I).length) :
    Clock I (fun d => perOrder I d + sharedTicks (Exec.core I).length I.n) := by
  intro d valid
  have run := literalCost_clock I d valid
  have eq : perOrder I d = (rootTimes I d).sum := by
    rw [perOrder, dite_eq_left (And.intro valid pos), rootTimes]
    exact congrArg List.sum (solveLog_independent I d (nodes I).reverse
      (fun _ ht => ⟨valid, pos, List.mem_reverse.mp ht⟩) List.nil).symm
  dsimp only
  rw [eq, ← call_roots I d valid pos]
  exact run

theorem independent_times (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    let w := (automatic I).result
    (pairedLiteral I).result.last = outside w.last w.cuts +
        (w.cuts.map (perOrder I)).sum +
        (Exec.candidates I).card * sharedTicks (Exec.core I).length I.n ∧
    (adaptiveLiteral I).result.last =
      (pairedLiteral I).result.last + (Exec.candidates I).card * offset I :=
  literal_times_common I pos lt (perOrder I) (sharedTicks (Exec.core I).length I.n)
    (independent_clock I pos)

end HasseCounting.Stack.SampleSweep.Segment
