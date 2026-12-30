import HasseDispatchBatch

/-! Predicted coverage of the later windows in samples six and seven.
The native logs must be checked independently of these counts. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch
open Probes
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def laterBatch := [25,26,27,29,30,31]

theorem sample_six :
    physical 25 = [2,56,990145178718259,120867331368,560,8243] ∧
    physical 26 = [1,56,1572565427292632,191963553096,1288,472] ∧
    physical 27 = [0,56,2154985675867005,263059774880,168,7037] := by
  decide +kernel

theorem sample_seven :
    physical 29 = [3,56,990145178718443,120867331368,560,8427] ∧
    physical 30 = [2,56,1572565427292816,191963553096,1288,656] ∧
    physical 31 = [1,56,2154985675867189,263059774880,168,7221] := by
  decide +kernel

theorem later_counts :
    (batch ++ laterBatch).Pairwise (fun p q => hi p < lo q) ∧
    (laterBatch.map (fun p => (fileScan p).parts)).sum = 336 ∧
    (laterBatch.map (fun p => (fileScan p).size)).sum = 9435392563756344 ∧
    (laterBatch.map (fun p => (fileScan p).tally (· / 8192))).sum = 1151781318688 ∧
    (laterBatch.map (fun p => (fileScan p).tally (fun n => n%8192/256))).sum = 4032 ∧
    (laterBatch.map (fun p => (fileScan p).tally (· % 256))).sum = 32056 ∧
    8192*1151781318688 + 256*4032 + 32056 = 9435392563756344 := by
  decide +kernel

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch
