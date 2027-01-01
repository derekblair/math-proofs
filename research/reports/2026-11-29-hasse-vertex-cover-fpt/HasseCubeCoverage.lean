import HasseAdjacentChecks
import HasseStrictWidth
import HasseSquareRows

/-! The 256 absolute intervals in the empty-input cube check. Relate
the numerical schedule to the compiled route. The following statements
concern Lean's own individual checks, not the implementation of SIMD. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Cube
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def row (j : ℕ) := 2121056 + (66283*66283-66283-2121056)*j/256

def cut (j : ℕ) :=
  widthBoundary 0 + squareTicks 66283 0 66283 + 66283 + 2 + row j * (2*66283+3)

theorem increasing : Monotone cut := by
  intro i j le
  unfold cut row
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_left
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ le)

theorem endpoints :
    cut 0 = 289975032610 ∧ cut 256 = 582433430571360 ∧
    cut 256 - cut 0 = 582143455538750 ∧
    widthBoundary 0 ≤ cut 0 ∧ cut 256 ≤ widthBoundary 0 + finishCost 66283 0 := by
  decide +kernel

theorem coverage (i : ℕ) :
    Issued.Contains (Tandem.adjacent cut 256) i ↔
      289975032610 ≤ i ∧ i < 582433430571360 := by
  rw [Tandem.adjacent_iff increasing,endpoints.1,endpoints.2.1]

/-- Every absolute position is queried against the twelve independently
specified packets. No supplied state or success premise. -/
def want (i : ℕ) := (WidthPackets.readWord (WidthPackets.plan 66283) (i-widthBoundary 0)).getD 0

theorem checked (a b : ℕ) :
    Tandem.checkRanges (Points.antichain 0) a b want (Tandem.adjacent cut 256) = true := by
  have h := (emptyCore_iff (Points.antichain 0)).mpr (Points.antichain_cover 0)
  rw [Tandem.check_adjacent _ _ _ _ increasing, Tandem.check_interval]
  intro i lo hi
  have left := endpoints.2.2.2.1.trans lo
  have right := hi.trans_le endpoints.2.2.2.2
  let j := i - widthBoundary 0
  have fits : j < finishCost 66283 0 := by unfold j; omega
  have index := Tandem.predict_width (Points.antichain 0) h j fits
  have word := Tandem.predict_list (Points.antichain 0) j fits
  change (allCodes (Points.antichain 0))[widthBoundary 0+j]? = _ at index
  change (widthWords 66283 0)[j]? = _ at word
  change _ = some ((WidthPackets.readWord (WidthPackets.plan 66283) j).getD 0)
  rw [WidthPackets.readWord_eq,WidthPackets.plan_words 66283 (by decide),word]
  have start : widthBoundary 0+j = i := Nat.add_sub_of_le left
  rewrite [← start,Option.getD_some]
  exact index

/-- The normalized union up to the end of width construction includes
the header prefix and both earlier restarts. The three doublings are
the sole remaining gap before the last five drains. -/
def windows : Issued.Ranges :=
  [(0,cut 0),(cut 0,cut 256),(582433430571360,582446611078478),
    (10774800961130038,widthBoundary 0 + finishCost 66283 0)]

theorem residual :
    let stop := widthBoundary 0 + finishCost 66283 0
    Issued.count stop windows = some 582451004713422 ∧
      Issued.gaps stop windows = [(582446611078478,10774800961130038)] := by
  have sorted : windows.mergeSort (fun a b => decide (a.1 ≤ b.1)) = windows := by
    apply List.mergeSort_of_pairwise
    decide +kernel
  unfold Issued.count Issued.gaps
  rw [sorted]
  decide +kernel

end HasseCounting.Stack.SampleSweep.Segment.Witness.Cube
