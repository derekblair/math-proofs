import HasseDivisionSchedule

/-! Use every periodic probe of every sample division. Compute the
row and scan from the dispatch clock by quotient and remainder.
Neither operation depends on an expanded instruction list. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Probes
open Replay.Columns
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def lo (p : ℕ) := width*width/3 + width/5 + p*(width*width) + 1
def start (p : ℕ) := entry (p/4)
def index (p : ℕ) := (lo p-start p)/(4*width+5)
def offset (p : ℕ) := (lo p-start p)%(4*width+5)-1
def phase (p : ℕ) := offset p/(width+1)
def column (p : ℕ) := offset p%(width+1)
def hi (p : ℕ) := start p + index p*(4*width+5) + (phase p+1)*(width+1) - 4096

private def valid (p : ℕ) : Bool := decide (
  index p < pad ∧ phase p < 4 ∧ 1 ≤ column p ∧ column p + (hi p-lo p) ≤ pad ∧
  lo p < hi p ∧ hi p < lo (p+1) ∧
  lo p = start p + (index p*(4*width+5)+1+phase p*(width+1)+column p))

private theorem schedule : (List.range 196).all valid = true := by decide +kernel

theorem address (p : ℕ) (h : p < 196) :
    index p < pad ∧ phase p < 4 ∧ 1 ≤ column p ∧ column p + (hi p-lo p) ≤ pad ∧
    lo p < hi p ∧ hi p < lo (p+1) ∧
    lo p = start p + (index p*(4*width+5)+1+phase p*(width+1)+column p) := by
  have ok := List.all_eq_true.mp schedule p (List.mem_range.mpr h)
  unfold valid at ok
  exact of_decide_eq_true ok

theorem prediction (p j : ℕ) (h : p < 196) (lt : j < hi p-lo p) :
    (localWords width)[lo p+j-start p]? = some 793 := by
  obtain ⟨r,s,l,u,_,_,base⟩ := address p h
  have hit := unit_div_word pad (index p) (phase p) (column p+j) r s (by omega) (by omega)
  rw [base,Nat.add_assoc (start p),Nat.add_sub_cancel_left,Nat.add_assoc]
  exact hit

/-- The first probe intervals are a subset of this schedule. -/
theorem first (k : ℕ) (h : k < 49) :
    lo (4*k) = left k ∧ hi (4*k) = right k ∧
    index (4*k) = row k ∧ phase (4*k) = scan k := by
  interval_cases k <;> decide +kernel

theorem sizes :
    total 8 = 3261799441147154 ∧
    ((List.range 196).map fun p => hi p-lo p).sum = 251145639389494206 := by
  decide +kernel

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Probes
