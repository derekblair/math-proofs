import HasseUnitDivision

/-! The first periodic probe of each of the 49 sample divisions,
counting from the input header. The arithmetic here locates the
corresponding instructions in the local trace for one divided by one.
The live machine checks the absolute clocks separately. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
open Replay.Columns
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def pad : ℕ := 2329680994297495
def width := pad+1

def entry (k : ℕ) :=
  2233290473914583023 + k*(4*width*width+69*width+77) +
    (18*width+27)*(49*k-k*(k-1)/2)

def row (k : ℕ) :=
  let u := k/2
  194140082857884 - 480*u + 9*u*u - k%2*(237-9*u)

def scan (k : ℕ) := 3*(1-k%2)

def left (k : ℕ) := width*width/3 + width/5 + 4*k*width*width + 1
def right (k : ℕ) := entry k + row k*(4*width+5) + (scan k+1)*(width+1) - 4096
def col (k : ℕ) := width-4096-(right k-left k)

theorem address (k : ℕ) (h : k < 49) :
    row k < pad ∧ (scan k = 0 ∨ scan k = 3) ∧ 1 ≤ col k ∧
    col k + (right k-left k) ≤ pad ∧ left k < right k ∧ right k < left (k+1) ∧
    left k = entry k + (row k*(4*width+5)+1+scan k*(width+1)+col k) := by
  interval_cases k <;> decide +kernel

def localWords (w : ℕ) := divWords (bits w 1).reverse (bits w 1) (bits w 0)

/-- No expansion of a complete row, even at the last column of a gap. -/
theorem local_word (k j : ℕ) (h : k < 49) (lt : j < right k-left k) :
    (localWords width)[left k+j-entry k]? = some 793 := by
  obtain ⟨r,s,lo,hi,_,_,base⟩ := address k h
  have hit := unit_div_word pad (row k) (scan k) (col k+j) r (by omega) (by omega) (by omega)
  rw [base,Nat.add_assoc (entry k),Nat.add_sub_cancel_left,Nat.add_assoc]
  exact hit

def total (n : ℕ) := ((List.range n).map fun k => right k-left k).sum

theorem totals :
    width = 8*66283^3 ∧ total 4 = 1630899720571995 ∧ total 49 = 19978521577157154 := by
  decide +kernel

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
