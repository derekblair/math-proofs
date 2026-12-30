import HasseArithmeticClock

/-! On empty cores the original paired controller still visits the
grid. Its kernel assembles two operands and divides at each retained
point. Neither pending work nor the record prefix affects the price. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT Reg
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
local notation:max s "[" k " ↦ " v "]" => Function.update s k v

def emptyPointTicks (I : Input) (t : ℕ) :=
  emptyTicks (Reader.pairWidth (Exec.core I).length I.n - 1) I.n t + 1

theorem empty_point (I : Input) (d : Cut) (h : (Exec.core I).length = 0)
    (valid : Valid I d) (t : ℕ) (ht : t ∈ nodes I) (rest : List ℕ) (out : List Bool) :
    (measurePoint I d t rest out).1 = emptyPointTicks I t := by
  have member := ht
  rw [nodes, Reader.tableNodes_eq] at member
  have order : Points.order I d.index = [] :=
    List.length_eq_zero_iff.mp ((Points.pick_length I d.index).trans h)
  have bound : Points.interpWidth I.n ≤ width I := Reader.width_output _ _
  have hw : width I = width I - 1 + 1 :=
    (Nat.sub_add_cancel ((Points.interpWidth_pos I.n).trans bound)).symm
  have run := emptySolve_exact I d.index t order member (width I - 1) hw
    (Reader.retained I).length rest out
  rw [← hw] at run
  let v := bank (context I d.index) (width I) (Reader.retained I).length rest out
  have test := Layout.emptyCode_unary (A := core) (n := (Exec.core I).length)
    (s := v[point ↦ unary t][z ↦ enc (width I) t]) rfl
  rw [decide_eq_true h] at test
  have whole : Runs pairedSample (v[point ↦ unary t][z ↦ enc (width I) t])
      (v[z ↦ enc (width I) t][total ↦ enc (width I) (numerator I d.index t)])
      (emptyPointTicks I t) := Runs.yes test run
  have ok : Valid I d ∧ t ∈ nodes I := ⟨valid, ht⟩
  have eq := (doubling_spec (sample_reaches I d t ok rest out)
    (Replay.flowTrial_cutoff whole (sampleCells_eq I d t rest out))).1
  simp only [measurePoint, dite_eq_left ok, eq]

theorem empty_points (I : Input) (d : Cut) (h : (Exec.core I).length = 0)
    (valid : Valid I d) :
    pointTimes I d = (nodes I).reverse.map (emptyPointTicks I) := by
  have aux (ts : List ℕ) (out : List Bool) (mem : ∀ t ∈ ts, t ∈ nodes I) :
      solveLog (measurePoint I d) (width I) ts out = ts.map (emptyPointTicks I) := by
    induction ts generalizing out with
    | nil => rfl
    | cons t ts ih =>
      rw [solveLog, List.map_cons]
      exact congrArg₂ List.cons (empty_point I d h valid t (mem t List.mem_cons_self) ts out)
        (ih _ (fun u hu => mem u (List.mem_cons_of_mem _ hu)))
  exact aux _ List.nil (fun _ ht => List.mem_reverse.mp ht)

def emptyInterpolationTicks (I : Input) :=
  let h := (Exec.core I).length
  gridFixed h I.n + Layout.gridVisits h I.n (Minor.compactInspection (Layout.width h I.n)) +
    ((nodes I).reverse.map (emptyPointTicks I)).sum + commonTicks I

theorem empty_clock (I : Input) (h : (Exec.core I).length = 0) :
    Clock I (fun _ => emptyInterpolationTicks I) := by
  intro d valid
  have run := production_clock I d valid
  change Runs pairedInterpolation (before I d) (afterCall I d)
    (variableTicks I d + commonTicks I) at run
  rw [variableTicks, gridDuration_eq, gridTicks_compact, empty_points I d h valid] at run
  exact run

end HasseCounting.Stack.SampleSweep.Segment
