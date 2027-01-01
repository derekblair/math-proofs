import HasseMiddleGaps
import HasseDivisionProbes

/-! A count equal to the whole interval length certifies a constant
word on every instruction, even across row or band boundaries. Apply
this test to the 196 probes using one live middle cycle per division. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.MiddleCycle
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {s : Active} {fuel m : ℕ} {v : File Bus} {t : Tile} {I : Input}

theorem constant_run (entry : Aligned I s) (ok : discover s fuel m = some (v,t))
    (z lo hi : ℕ) (left : s.acc.steps ≤ lo) (order : lo ≤ hi)
    (right : hi ≤ s.acc.steps+t.ticks)
    (hits : t.countBetween z (lo-s.acc.steps) (hi-s.acc.steps) = hi-lo) (a b : ℕ) :
    Tandem.checkInterval I a b (fun _ => z) (lo,hi) = true := by
  rw [frequency entry ok z (lo-s.acc.steps) (hi-s.acc.steps) (Nat.sub_le_sub_right order _)
      (by omega),Nat.add_sub_of_le left,
    show hi-s.acc.steps-(lo-s.acc.steps) = hi-lo by omega] at hits
  let xs := ((allCodes I).drop lo).take (hi-lo)
  have len : xs.length = hi-lo := by
    apply le_antisymm
    · simp only [xs,List.length_take]
      omega
    · exact hits.ge.trans (List.length_filter_le _ _)
  have eq : xs = List.replicate (hi-lo) z := by
    have full : (xs.filter (· == z)).length = xs.length := hits.trans len.symm
    rw [List.length_filter_eq_length_iff] at full
    exact List.eq_replicate_iff.mpr ⟨len,fun w hw => beq_iff_eq.mp (full w hw)⟩
  rw [Tandem.check_interval]
  intro i l r
  have lt : i-lo < hi-lo := by omega
  have word : xs[i-lo]? = some z := by rw [eq,List.getElem?_replicate_of_lt lt]
  rwa [show xs = ((allCodes I).drop lo).take (hi-lo) from rfl,
    List.getElem?_take_of_lt lt,List.getElem?_drop,Nat.add_sub_of_le l] at word

open DivisionGaps.Probes

def sampleStart (p : ℕ) := DivisionGaps.Probes.start p + margin*(4*DivisionGaps.width+5)
def sampleLength := (DivisionGaps.width-2*margin)*(4*DivisionGaps.width+5)

private def covers (p : ℕ) := decide
  (sampleStart p ≤ lo p ∧ lo p < hi p ∧ hi p ≤ sampleStart p + sampleLength)

private theorem all_probes : (List.range 196).all covers = true := by decide +kernel

theorem sample_bounds (p : ℕ) (bound : p < 196) :
    sampleStart p ≤ lo p ∧ lo p < hi p ∧ hi p ≤ sampleStart p + sampleLength := by
  have pass := List.all_eq_true.mp all_probes p (List.mem_range.mpr bound)
  unfold covers at pass
  exact of_decide_eq_true pass

theorem sample_probe (p : ℕ) (bound : p < 196) (entry : Aligned I s)
    (ok : discover s fuel m = some (v,t)) (time : s.acc.steps = sampleStart p)
    (size : t.ticks = sampleLength)
    (hits : t.countBetween 793 (lo p-s.acc.steps) (hi p-s.acc.steps) = hi p-lo p) (a b : ℕ) :
    Tandem.checkInterval I a b (fun _ => 793) (lo p,hi p) = true := by
  obtain ⟨l,o,r⟩ := sample_bounds p bound
  exact constant_run entry ok 793 (lo p) (hi p) (time.le.trans l) o.le
    (r.trans (Nat.add_le_add time.ge size.ge)) hits a b

/-- Arithmetic of the two proposed inventories, given the pass counts.
The two stops share all sixteen selected first probes. -/
def volume (mul div : ℕ) :=
  let w := DivisionGaps.width
  (w-2*margin)*(mul*(2*w+3)+div*(4*w+5))

theorem sizes :
    DivisionGaps.total 16 = 6523598882305812 ∧
    DivisionGaps.total 16 - DivisionGaps.total 12 = 1630899720580623 ∧
    volume 202 49 = 3256448121068780344508173031936328 ∧
    volume 4949 50 = 54806021877587575002806527954545240 := by
  decide +kernel

end HasseCounting.Stack.SampleSweep.Segment.Witness.MiddleCycle
