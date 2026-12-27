import HasseRecordClock
import HasseSweepTime

/-! Run only the original point kernels. The table grows using each
actual return word. In particular, no convolution oracle is used to
synthesize the already computed part of the table. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def nodes (I : Input) := Reader.tableNodes (Exec.core I).length I.n

/-- The same nine populated stacks as at the kernel entry. Keep the
full context, including the remaining samples and completed records. -/
def sampleCells (I : Input) (d : Cut) (t : ℕ) (rest : List ℕ) (out : List Bool) :
    Replay.Cells Reg :=
  let h := (Exec.core I).length
  let W := Reader.pairWidth h I.n
  [(.point, unary t), (.z, enc W t), (.pw, unary W), (.size, unary I.n),
   (.core, unary h), (.counts, ulist (Loop.roundCensus I d.index)),
   (.samples, ulist rest), (.tab, out), (.idx, unary (nodes I).length)]

theorem sampleCells_eq (I : Input) (d : Cut) (t : ℕ) (rest : List ℕ) (out : List Bool) :
    Replay.store (sampleCells I d t rest out) =
      (bank (context I d.index) (width I) (Reader.retained I).length rest out)
        [Reg.point ↦ unary t][Reg.z ↦ enc (width I) t] := by
  unfold sampleCells nodes
  rw [Reader.tableNodes_eq]
  funext x
  cases x <;> rfl

theorem sample_reaches (I : Input) (d : Cut) (t : ℕ)
    (ok : Valid I d ∧ t ∈ nodes I) (rest : List ℕ) (out : List Bool) :
    Reaches (Replay.flowTrial pairedSample (sampleCells I d t rest out)) := by
  have ht : t ∈ Reader.retained I := by
    rw [← Reader.tableNodes_eq]
    exact ok.2
  obtain ⟨_, _, run⟩ :=
    pairedSample_runs I I.n (hasseCover_at_most_n I) d.index ok.1.1 ok.1.2 t ht rest out
  exact reaches_of_cutoff (Replay.flowTrial_cutoff run (sampleCells_eq I d t rest out))

def measurePoint (I : Input) (d : Cut) : Measurement := fun t rest out =>
  if ok : Valid I d ∧ t ∈ nodes I then
    let trial := Replay.flowTrial pairedSample (sampleCells I d t rest out)
    let result := (doubling trial (sample_reaches I d t ok rest out)).result
    (result.1, result.2 .total)
  else (0, [])

theorem measurePoint_spec (I : Input) (d : Cut) (valid : Valid I d) :
    Measures (measurePoint I d) pairedSample (context I d.index) (width I)
      (Reader.retained I).length (Reader.retained I) (numerator I d.index) := by
  intro t ht rest out
  have ok : Valid I d ∧ t ∈ nodes I := by
    rw [nodes, Reader.tableNodes_eq]
    exact ⟨valid, ht⟩
  obtain ⟨_, _, run⟩ :=
    pairedSample_runs I I.n (hasseCover_at_most_n I) d.index valid.1 valid.2 t ht rest out
  have eq := (doubling_spec (sample_reaches I d t ok rest out)
    (Replay.flowTrial_cutoff run (sampleCells_eq I d t rest out))).1
  simp only [measurePoint, dite_eq_left ok, eq]
  exact ⟨rfl, run⟩

def pointTimes (I : Input) (d : Cut) :=
  solveLog (measurePoint I d) (Reader.pairWidth (Exec.core I).length I.n) (nodes I).reverse []

theorem pointTimes_length (I : Input) (d : Cut) :
    (pointTimes I d).length = (Reader.retained I).length := by
  rw [pointTimes, solveLog_length, List.length_reverse, nodes, Reader.tableNodes_eq]

def sweepTicks (h n : ℕ) :=
  let ts := Reader.tableNodes h n
  sweepCharge (Layout.points h n) (Reader.pairWidth h n) ts.length ts.sum

/-- The original mask reader and sweep have exactly the combined cost
of the logged invocations and a charge common to every core order. -/
theorem pairedSweep_exact (I : Input) (d : Cut) (valid : Valid I d) :
    Runs pairedSweep (masked (context I d.index) (width I) (limit I) (bit I d.index))
      (output (context I d.index) (width I) (Reader.retained I) (numerator I d.index))
      (sweepTicks (Exec.core I).length I.n + (pointTimes I d).sum) := by
  have hw : width I - 1 + 1 = width I := by
    have h : Points.interpWidth I.n ≤ width I := Reader.width_output _ _
    unfold Points.interpWidth at h
    omega
  have eq : Reader.kept (bit I d.index) (limit I) = Reader.retained I := by
    have h := Reader.retained_round I d.index
    rw [show (Points.order I d.index).length = (Exec.core I).length from
      Points.pick_length I d.index] at h
    unfold bit limit
    simpa only [vertex_card] using h
  have run := fromMask_exact (read := measurePoint I d) (p := pairedSample)
    (u := context I d.index) (w := width I - 1) (num := numerator I d.index)
    (bit I d.index) (limit I)
  rw [hw, eq] at run
  rw [pointTimes, nodes, sweepTicks, Reader.tableNodes_eq]
  exact run (measurePoint_spec I d valid)

end HasseCounting.Stack.SampleSweep.Segment
