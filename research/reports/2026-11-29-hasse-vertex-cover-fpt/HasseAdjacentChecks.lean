import HasseStreamWindows

/-! Divide a continuous interval into independently started checks.
A position at a shared endpoint is assigned to the later interval.
The index of the check containing any given position is unique. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
open HasseVertexCoverFPT Replay.Batch

def adjacent (cut : ℕ → ℕ) (n : ℕ) : Issued.Ranges :=
  (List.range n).map (fun j => (cut j,cut (j+1)))

theorem adjacent_iff {cut : ℕ → ℕ} (inc : Monotone cut) (n i : ℕ) :
    Issued.Contains (adjacent cut n) i ↔ cut 0 ≤ i ∧ i < cut n := by
  have mem : Issued.Contains (adjacent cut n) i ↔
      ∃ j < n, cut j ≤ i ∧ i < cut (j+1) := by
    constructor
    · rintro ⟨r,h,lo,hi⟩
      obtain ⟨j,lt,rfl⟩ := List.mem_map.mp h
      exact ⟨j,List.mem_range.mp lt,lo,hi⟩
    · rintro ⟨j,lt,lo,hi⟩
      exact ⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr lt,rfl⟩,lo,hi⟩
  rw [mem]
  constructor
  · rintro ⟨j,lt,lo,hi⟩
    exact ⟨(inc (Nat.zero_le j)).trans lo,hi.trans_le (inc (Nat.succ_le_of_lt lt))⟩
  · clear mem
    induction n with
    | zero => rintro ⟨lo,hi⟩; exact (not_lt.mpr lo hi).elim
    | succ n ih =>
      rintro ⟨lo,hi⟩
      rcases lt_or_ge i (cut n) with hit | next
      · obtain ⟨j,lt,low,high⟩ := ih ⟨lo,hit⟩
        exact ⟨j,Nat.lt_succ_of_lt lt,low,high⟩
      · exact ⟨n,Nat.lt_succ_self _,next,hi⟩

theorem adjacent_unique {cut : ℕ → ℕ} (inc : Monotone cut) {i j k : ℕ}
    (left : cut j ≤ i ∧ i < cut (j+1)) (right : cut k ≤ i ∧ i < cut (k+1)) : j = k := by
  rcases lt_trichotomy j k with lt | same | gt
  · exact (not_lt.mpr ((inc (Nat.succ_le_of_lt lt)).trans right.1) left.2).elim
  · exact same
  · exact (not_lt.mpr ((inc (Nat.succ_le_of_lt gt)).trans left.1) right.2).elim

/-- Splitting makes no difference to the Boolean result, including
on errors, zero intervals, repeated cuts and early halt. -/
theorem check_adjacent (I : Input) (a b : ℕ) (want : ℕ → ℕ)
    {cut : ℕ → ℕ} (inc : Monotone cut) (n : ℕ) :
    checkRanges I a b want (adjacent cut n) = true ↔
      checkInterval I a b want (cut 0,cut n) = true := by
  rw [check_ranges,check_interval]
  simp only [adjacent_iff inc,and_imp]

end HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
