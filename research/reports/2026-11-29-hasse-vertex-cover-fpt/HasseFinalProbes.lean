import HasseSplitInterior
import HasseDivisionProbes

/-! Four probe interiors of the final unsigned division. The absolute
dispatch clock and the product of factorials are predictions. Check
both against the live run, independently of the schedule arithmetic. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.FinalScan
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def dispatch : ℕ := 54784312224218839120425885034145560
def operand : ℕ := ((List.range 49).map fun i => i.factorial ^ 2).prod
def lo (k : ℕ) := Probes.lo (10094+k)
def index (k : ℕ) := (lo k-dispatch)/(4*width+5)
def phase (k : ℕ) := ((lo k-dispatch)%(4*width+5)-1)/(width+1)
def hi (k : ℕ) := dispatch + index k*(4*width+5) + (phase k+1)*(width+1) - 4096
def pivot (k : ℕ) := hi k - (phase k%2)*4319
def boundary (k j : ℕ) := lo k + (pivot k-lo k)*j/56
def slices (k : ℕ) := Tandem.adjacent (boundary k) 56

/-- A rewind reaches the 8414-bit divisor before the last window.
Begin with its preceding zero, then read bits 8413 down to 4096. -/
def suffix (k : ℕ) :=
  (List.range (hi k-pivot k)).map fun j =>
    if operand.testBit (8414-j) then (923 : ℕ) else 793

def expected (k : ℕ) := Interior.mixed (pivot k-lo k) 793 (suffix k)

theorem bounds (k : ℕ) (lt : k < 4) :
    lo k < pivot k ∧ pivot k ≤ hi k ∧ hi k < lo (k+1) ∧
    hi k - pivot k = (k%2)*4319 ∧
    boundary k 0 = lo k ∧ boundary k 56 = pivot k := by
  interval_cases k <;> decide +kernel

theorem monotone (k : ℕ) : Monotone (boundary k) := by
  intro i j le
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ le)) _

theorem schedule :
    (List.range 4).map phase = [2,1,0,3] ∧
    (List.range 4).map (fun k => hi k-lo k) =
      [407724930100735,990145178675108,1572565427249481,2154985675823853] := by
  decide +kernel

/-- A successful comparison with the whole scan gives all 56
separately started checks as well as the remaining literal interval. -/
theorem checks {I : Input} {keep : ℕ → Bool} {p : Recorder I keep}
    {a : Passage p} {k fuel : ℕ} (lt : k < 4)
    (ok : Interior.readGap p (lo k) (hi k) fuel = some a)
    (eq : Interior.encode a.parts = expected k) (d e : ℕ) :
    Tandem.checkRanges I d e (fun _ => 793) (slices k) = true ∧
    Tandem.checkInterval I d e (fun i => ((suffix k)[i-pivot k]?).getD 0)
      (pivot k,hi k) = true := by
  obtain ⟨pos,le,_,_,first,last⟩ := bounds k lt
  exact Interior.split_checks ok ⟨pos.le,le⟩ eq (monotone k) first last d e

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.FinalScan
