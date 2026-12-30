import HasseProbeFields

/-! A native receipt contains the global clocks and the *return* file.
Every pair of cuts, including non-adjacent ones, is linked by an
exact number of two-read, two-write columns on the calculated file. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Transfer

structure Scan where
  w : ℕ
  row : ℕ
  phase : ℕ
  col : ℕ
  start : ℕ
  size : ℕ
  parts : ℕ

namespace Scan
variable (s : Scan)

def Valid := s.row+1 < s.w ∧ s.phase < 4 ∧ 0 < s.col ∧
  s.col+s.size < s.w ∧ 0 < s.parts ∧ s.parts ≤ s.size

instance : Decidable s.Valid := by unfold Valid; infer_instance

def offset (j : ℕ) := s.size*j/s.parts
def clock (j : ℕ) := s.start+s.offset j
def state (j : ℕ) := live s.w s.row s.phase (s.col+s.offset j)

def record (p j : ℕ) :=
  [p,j,s.clock j,s.clock (j+1),s.clock (j+1)-s.clock j,s.phase,793] ++
    shape s.w s.row s.phase (s.col+s.offset (j+1))

theorem ends (ok : s.Valid) :
    s.clock 0 = s.start ∧ s.clock s.parts = s.start+s.size := by
  simp only [clock,offset,Nat.mul_zero,Nat.zero_div,Nat.add_zero,
    Nat.mul_div_cancel _ ok.2.2.2.2.1,and_self]

theorem increasing (ok : s.Valid) (j : ℕ) : s.clock j < s.clock (j+1) := by
  have pos := ok.2.2.2.2.1
  have h := Nat.div_le_div_right (Nat.add_le_add_left ok.2.2.2.2.2 (s.size*j)) (c := s.parts)
  rw [Nat.add_div_right _ pos] at h
  unfold clock offset
  rw [Nat.mul_succ]
  omega

theorem across (ok : s.Valid) {j k : ℕ} (le : j ≤ k) (last : k ≤ s.parts) :
    Run s.phase (s.clock k-s.clock j) (s.state j) (s.state k) ∧
    fields (s.state k) = shape s.w s.row s.phase (s.col+s.offset k) := by
  obtain ⟨row,_,lo,hi,pos,_⟩ := ok
  have a : s.offset j ≤ s.offset k := Nat.div_le_div_right (Nat.mul_le_mul_left _ le)
  have b : s.offset k ≤ s.size := by
    have h : s.offset k ≤ s.offset s.parts := Nat.div_le_div_right (Nat.mul_le_mul_left _ last)
    simpa only [offset,Nat.mul_div_cancel _ pos] using h
  have eq : s.col+s.offset j+(s.clock k-s.clock j) = s.col+s.offset k := by
    unfold clock
    omega
  have run := transfer s.w s.row s.phase (s.col+s.offset j) (s.clock k-s.clock j)
    (by omega) (by omega)
  rw [eq] at run
  exact ⟨run,fields_live _ _ _ _ row (by omega) (by omega)⟩

theorem receipt (ok : s.Valid) (p j : ℕ) (lt : j < s.parts) :
    let n := s.clock (j+1)-s.clock j
    0 < n ∧ Run s.phase n (s.state j) (s.state (j+1)) ∧
    s.record p j = [p,j,s.clock j,s.clock (j+1),n,s.phase,793] ++ fields (s.state (j+1)) := by
  obtain ⟨run,eq⟩ := s.across ok (Nat.le_succ j) lt
  exact ⟨Nat.sub_pos_of_lt (s.increasing ok j),run,by rw [record,eq]⟩

end Scan
end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Transfer
