import HasseDispatchAlignment

/-! Arithmetic for the seven later probes after the probe 14 restart.
The counts use the floor cuts within each scan. The claims here are
predictions. Actual observation requires the seven native logs. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch
open Probes
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def batch := [15,17,18,19,21,22,23]

theorem sample_five :
    physical 21 = [3,56,990145178718070,120867331368,560,8054] ∧
    physical 22 = [2,56,1572565427292443,191963553096,1288,283] ∧
    physical 23 = [1,56,2154985675866816,263059774880,168,6848] := by
  decide +kernel

/-- Disjoint absolute intervals, with an exact decomposition into page,
vector and bit pairs. Each page consists of 8192 bits on each source. -/
theorem counts :
    batch.Pairwise (fun p q => hi p < lo q) ∧
    (batch.map (fun p => (fileScan p).parts)).sum = 392 ∧
    (batch.map (fun p => (fileScan p).size)).sum = 11590378239620504 ∧
    (batch.map (fun p => (fileScan p).tally (· / 8192))).sum = 1414841093568 ∧
    (batch.map (fun p => (fileScan p).tally (fun n => n%8192/256))).sum = 4200 ∧
    (batch.map (fun p => (fileScan p).tally (· % 256))).sum = 36248 ∧
    8192*1414841093568 + 256*4200 + 36248 = 11590378239620504 := by
  decide +kernel

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch
