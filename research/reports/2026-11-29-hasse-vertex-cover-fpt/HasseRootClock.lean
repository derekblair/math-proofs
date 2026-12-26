import HasseProductionTime

/-! On a nonempty core, start each solve with a packed target and
unit slot multiplicities. Account for dispatch, census packing,
initialization and release separately, including the unary point. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT Reg
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def rootFlow : Flow Reg := withActive (routed pairedRecursive)

/-- Reconstruct the entry to the recursive computation using the
actual order, pending points and table prefix. -/
def rootCells (I : Input) (d : Cut) (t : ℕ) (rest : List ℕ) (out : List Bool) :=
  let h := (Exec.core I).length
  let M := 2*h+2
  let xs := Loop.roundCensus I d.index
  let s := sampleCells I d t rest out
  let s := Replay.write (work 0) (targetWords (Reader.pairWidth h I.n) xs) s
  let s := Replay.write (work 4) (ulist (List.ofFn (fun _ : Fin M => 1))) s
  let s := Replay.write (work 5) [] s
  let s := Replay.write (work 6) [] s
  let s := Replay.write (work 7) [] s
  let s := Replay.write (work 8) [] s
  let s := Replay.write (work 9) [] s
  let s := Replay.write (work 10) (unary M) s
  Replay.write (work 11) (unary (types h - 1)) s

theorem rootCells_eq (I : Input) (d : Cut) (t : ℕ) (rest : List ℕ) (out : List Bool) :
    Replay.store (rootCells I d t rest out) = countedRoot I d.index t rest out := by
  have eq : targetWords (width I) (Loop.roundCensus I d.index) =
      Child.packed (width I) _ (Points.roundP I d.index) := by
    rw [Child.packed, ← census_rows]
    simp only [← List.map_reverse, List.map_map, Function.comp_def, targetWords]
  unfold width at eq
  simp only [rootCells, Replay.store_write, sampleCells_eq, eq, countedRoot, seededRoot,
    slotState, packedRoot, width, show unary 0 = [] from rfl]

private theorem root_run (I : Input) (d : Cut) (valid : Valid I d)
    (pos : 0 < (Exec.core I).length) (t : ℕ) (ht : t ∈ Reader.retained I)
    (rest : List ℕ) (out : List Bool) :
    ∃ m, Runs rootFlow (countedRoot I d.index t rest out)
      ((countedRoot I d.index t rest out)[total ↦ enc (width I) (numerator I d.index t)]) m := by
  have hn : Points.order I d.index ≠ [] := by
    intro e
    have len : (Points.order I d.index).length = (Exec.core I).length := Points.pick_length I d.index
    rw [e, List.length_nil] at len
    omega
  have ready := rootReady I d.index t rest out
  have solve := pairedRecords.tables.cells.operands.levels.positive.complete.point I d.index
    valid.1 valid.2 hn t ht rest out
  obtain ⟨m, _, run⟩ := withActive_runs (rootTarget I d.index) ready
    (t := (countedRoot I d.index t rest out)[total ↦ enc (width I) (numerator I d.index t)])
    ⟨ready.target, ready.width, ready.temp, ready.scratch⟩ solve
  exact ⟨m, run⟩

def AtRoot (I : Input) (d : Cut) (t : ℕ) : Prop :=
  Valid I d ∧ 0 < (Exec.core I).length ∧ t ∈ nodes I

instance (I : Input) (d : Cut) (t : ℕ) : Decidable (AtRoot I d t) := by
  unfold AtRoot
  infer_instance

theorem root_reaches (I : Input) (d : Cut) (t : ℕ) (ok : AtRoot I d t)
    (rest : List ℕ) (out : List Bool) :
    Reaches (Replay.flowTrial rootFlow (rootCells I d t rest out)) := by
  have ht := ok.2.2
  rw [nodes, Reader.tableNodes_eq] at ht
  obtain ⟨_, run⟩ := root_run I d ok.1 ok.2.1 t ht rest out
  exact reaches_of_cutoff (Replay.flowTrial_cutoff run (rootCells_eq I d t rest out))

def measureRoot (I : Input) (d : Cut) : Measurement := fun t rest out =>
  if ok : AtRoot I d t then
    let trial := Replay.flowTrial rootFlow (rootCells I d t rest out)
    let result := (doubling trial (root_reaches I d t ok rest out)).result
    (result.1, result.2 .total)
  else (0, [])

/-- All point-specific setup and cleanup costs equal this term plus t. -/
def rootCharge (h n W : ℕ) :=
  (9*n + 10*types h)*W + 20*n + 27*types h + 20*h + 36

private theorem wrap_root (I : Input) (d : Cut) (pos : 0 < (Exec.core I).length) (t : ℕ)
    (rest : List ℕ) (out : List Bool) {m : ℕ}
    (run : Runs rootFlow (countedRoot I d.index t rest out)
      ((countedRoot I d.index t rest out)[total ↦ enc (width I) (numerator I d.index t)]) m) :
    let v := bank (context I d.index) (width I) (Reader.retained I).length rest out
    Runs pairedSample (v[point ↦ unary t][z ↦ enc (width I) t])
      (v[z ↦ enc (width I) t][total ↦ enc (width I) (numerator I d.index t)])
      (m + rootCharge (Exec.core I).length I.n (width I) + t) := by
  intro v
  have test := Layout.emptyCode_unary (A := core) (n := (Exec.core I).length)
    (s := v[point ↦ unary t][z ↦ enc (width I) t]) rfl
  rw [decide_eq_false (Nat.ne_of_gt pos)] at test
  have bound : Points.interpWidth I.n ≤ width I := Reader.width_output _ _
  unfold Points.interpWidth at bound
  have hw : width I - 1 + 1 = width I := by omega
  have pack := packCensus_runs I d.index (width I - 1) (Reader.retained I).length t rest out
  rw [hw] at pack
  have finish := run.seq (release_runs I d.index t rest out (numerator I d.index t))
  have body := pack.seq ((initSlots_exact I d.index t rest out).seq
    ((rootCount_runs I d.index t rest out).seq finish))
  refine (Runs.no (p := emptySolve) test body).congr rfl ?_
  have dim : 1 ≤ types (Exec.core I).length := by unfold types; nlinarith
  unfold rootCharge initTicks releaseTime
  rw [Nat.sub_add_cancel dim, show 9*(width I-1)+23 = 9*width I+14 by omega]
  ring

theorem point_split (I : Input) (d : Cut) (t : ℕ) (ok : AtRoot I d t)
    (rest : List ℕ) (out : List Bool) :
    let r := measureRoot I d t rest out
    measurePoint I d t rest out =
      (r.1 + rootCharge (Exec.core I).length I.n (width I) + t, r.2) := by
  have ht := ok.2.2
  rw [nodes, Reader.tableNodes_eq] at ht
  have hp : Valid I d ∧ t ∈ nodes I := ⟨ok.1, ok.2.2⟩
  obtain ⟨_, run⟩ := root_run I d ok.1 ok.2.1 t ht rest out
  have inner := (doubling_spec (root_reaches I d t ok rest out)
    (Replay.flowTrial_cutoff run (rootCells_eq I d t rest out))).1
  have outer := (doubling_spec (sample_reaches I d t hp rest out)
    (Replay.flowTrial_cutoff (wrap_root I d ok.2.1 t rest out run)
      (sampleCells_eq I d t rest out))).1
  simp only [measureRoot, measurePoint, dif_pos ok, dif_pos hp, inner, outer,
    Function.update_self]

/-- The two logs thread the same numerators, including in the recursive
call on the tail. Only one constant and the point value change per row. -/
theorem solveLog_add (p r : Measurement) (W b : ℕ) (ts : List ℕ) (out : List Bool)
    (eq : ∀ t ∈ ts, ∀ rest prev, p t rest prev =
      ((r t rest prev).1 + b + t, (r t rest prev).2)) :
    (solveLog p W ts out).sum = (solveLog r W ts out).sum + b*ts.length + ts.sum := by
  induction ts generalizing out with
  | nil => simp [solveLog]
  | cons t ts ih =>
    have h := ih ((enc W t ++ (r t ts out).2) ++ out)
      (fun u hu => eq u (List.mem_cons_of_mem _ hu))
    simp only [solveLog, eq t List.mem_cons_self ts out, List.sum_cons, List.length_cons, h]
    ring

def rootTimes (I : Input) (d : Cut) :=
  solveLog (measureRoot I d) (Reader.pairWidth (Exec.core I).length I.n) (nodes I).reverse []

def rootSetup (h n : ℕ) :=
  let ts := Reader.tableNodes h n
  rootCharge h n (Reader.pairWidth h n) * ts.length + ts.sum

theorem pointTimes_eq (I : Input) (d : Cut) (valid : Valid I d)
    (pos : 0 < (Exec.core I).length) :
    (pointTimes I d).sum = (rootTimes I d).sum + rootSetup (Exec.core I).length I.n := by
  have eq := solveLog_add (measurePoint I d) (measureRoot I d) (width I)
    (rootCharge (Exec.core I).length I.n (width I)) (nodes I).reverse []
    (fun t ht => point_split I d t ⟨valid, pos, List.mem_reverse.mp ht⟩)
  rw [List.length_reverse, List.sum_reverse, Nat.add_assoc] at eq
  exact eq

def rootVariable (I : Input) (d : Cut) := gridDuration I d + (rootTimes I d).sum

def rootFixed (h n : ℕ) := productionCharge h n + rootSetup h n

theorem record_roots (I : Input) (d : Cut) (valid : Valid I d)
    (pos : 0 < (Exec.core I).length) :
    recordDuration I d = rootVariable I d + rootFixed (Exec.core I).length I.n := by
  rw [recordDuration_eq I d valid, variableTicks, pointTimes_eq I d valid pos,
    rootVariable, rootFixed]
  omega

theorem root_times (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    let w := (automatic I).result
    (pairedLiteral I).result.last = outside w.last w.cuts +
        (w.cuts.map (rootVariable I)).sum +
        (Exec.candidates I).card * (rootFixed (Exec.core I).length I.n + suffixTicks I) ∧
    (adaptiveLiteral I).result.last =
      (pairedLiteral I).result.last + (Exec.candidates I).card * offset I := by
  refine literal_times_common I pos lt (rootVariable I)
    (rootFixed (Exec.core I).length I.n + suffixTicks I) ?_
  intro d valid
  have run := record_clock I d valid
  change Runs pairedInterpolation (before I d) (afterCall I d) (recordDuration I d + suffixTicks I) at run
  rw [record_roots I d valid pos, Nat.add_assoc] at run
  exact run

end HasseCounting.Stack.SampleSweep.Segment
