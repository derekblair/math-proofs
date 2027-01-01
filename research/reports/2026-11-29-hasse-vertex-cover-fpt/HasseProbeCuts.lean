import HasseScanInterior
import HasseAdjacentChecks
import HassePairedGaps

/-! All 196 sample interiors. The old batch has 32 slices per
first probe and the later batch has 56. A successful grouped read
locates each cut on the actual machine, including the right endpoint. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Probes
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def parts (p : ℕ) := if p%4 = 0 then 32 else 56
def boundary (p j : ℕ) := lo p + (hi p-lo p)*j/parts p
def slices (p : ℕ) := Tandem.adjacent (boundary p) (parts p)

theorem monotone (p : ℕ) : Monotone (boundary p) := by
  intro i j le
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ le)) _

theorem ends (p : ℕ) (lt : p < 196) :
    boundary p 0 = lo p ∧ boundary p (parts p) = hi p := by
  have pos : 0 < parts p := by unfold parts; split <;> decide
  have room := (address p lt).2.2.2.2.1
  constructor
  · rw [boundary,Nat.mul_zero,Nat.zero_div,Nat.add_zero]
  · rw [boundary,Nat.mul_div_cancel _ pos,Nat.add_sub_of_le room.le]

theorem covers (p i : ℕ) (lt : p < 196) :
    Issued.Contains (slices p) i ↔ lo p ≤ i ∧ i < hi p := by
  rw [slices,Tandem.adjacent_iff (monotone p),(ends p lt).1,(ends p lt).2]

variable {I : Input} {keep : ℕ → Bool} {r : Recorder I keep} {a : Passage r} {fuel p : ℕ}

/-- Compare the entire sequence of adjacent checks with the live
band reader. The hypotheses make no assumption about a native log. -/
theorem checked (lt : p < 196) (ok : Interior.readGap r (lo p) (hi p) fuel = some a)
    (runs : Interior.encode a.parts = [(793,hi p-lo p)]) (d e : ℕ) :
    Tandem.checkRanges I d e (fun _ => 793) (slices p) = true := by
  rw [Tandem.check_ranges]
  intro i hit
  obtain ⟨left,right⟩ := (covers p i lt).mp hit
  have diff : i-lo p < hi p-lo p := by omega
  have word := (Interior.complete ok).2.2.2.2 (i-lo p) diff
  rw [runs,Interior.unpack,List.flatMap_singleton,List.getElem?_replicate_of_lt diff,
    Nat.add_sub_of_le left] at word
  exact word.symm

/-- The same cut can be sought from the probe or any earlier
slice boundary, at independent depths, with identical configuration. -/
theorem rejoin (lt : p < 196) (ok : Interior.readGap r (lo p) (hi p) fuel = some a)
    {j k : ℕ} (jk : j ≤ k) (last : k ≤ parts p) (d e f : ℕ) :
    let u := r.seek d (boundary p j-lo p)
    let v := u.seek e (boundary p k-boundary p j)
    let w := r.seek f (boundary p k-lo p)
    u.state.acc.steps = boundary p j ∧ v.state.acc.steps = boundary p k ∧
      w.state.acc.steps = boundary p k ∧
      cfg v.state.pc (memory v.state.stacks 0) = cfg w.state.pc (memory w.state.stacks 0) := by
  intro u v w
  obtain ⟨beginAt,_,finish,_,_⟩ := Interior.complete ok
  have fits := a.next.valid.path.le.trans_eq (paired_log I).2
  rw [finish] at fits
  have low := (ends p lt).1.ge.trans (monotone p (Nat.zero_le j))
  have mid := monotone p jk
  have high := (monotone p last).trans ((ends p lt).2.le.trans fits)
  have first : u.state.acc.steps = boundary p j := by
    unfold u
    rw [Recorder.seek_time,beginAt,Nat.add_sub_of_le low,min_eq_left (mid.trans high)]
  have second : v.state.acc.steps = boundary p k := by
    unfold v
    rw [Recorder.seek_time,first,Nat.add_sub_of_le mid,min_eq_left high]
  have direct : w.state.acc.steps = boundary p k := by
    unfold w
    rw [Recorder.seek_time,beginAt,Nat.add_sub_of_le (low.trans mid),min_eq_left high]
  exact ⟨first,second,direct,Recorder.same_config v.valid.path w.valid.path (second.trans direct.symm)⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Probes
