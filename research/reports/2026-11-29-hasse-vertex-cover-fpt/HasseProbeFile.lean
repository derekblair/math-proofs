import HasseDivisionProbes
import HasseSampleTwoReceipts

/-! Relate the calculated six-tape files to the division word trace.
The reference here is local division of one by one. The absolute
dispatch clock on the paired machine remains a separate obligation. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Probes
open Transfer
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def fileScan (p : ℕ) := atProbe width (start p) p

theorem sample_file {p : ℕ} (a : 9 ≤ p) (b : p ≤ 11) :
    sampleTwo p = fileScan p := by
  have eq : p/4 = 2 := by omega
  unfold sampleTwo fileScan start
  rw [eq]
  rfl

private theorem room : (List.range 196).all
    (fun p => decide ((if p%4 = 0 then 32 else 56) ≤ hi p-lo p)) = true := by
  decide +kernel

theorem file_valid (p : ℕ) (h : p < 196) : (fileScan p).Valid := by
  obtain ⟨r,s,l,u,_⟩ := address p h
  have enough := List.all_eq_true.mp room p (List.mem_range.mpr h)
  change index p + 1 < pad+1 ∧ phase p < 4 ∧ 0 < column p ∧
    column p + (hi p-lo p) < pad+1 ∧
    0 < (if p%4 = 0 then 32 else 56) ∧ (if p%4 = 0 then 32 else 56) ≤ hi p-lo p
  exact ⟨Nat.succ_lt_succ r,s,l,Nat.lt_succ_of_le u,by split <;> decide,of_decide_eq_true enough⟩

/-- Every position in a predicted return record is an action of word
793 at the indicated offset in the arithmetic routine. -/
theorem file_receipt {p j : ℕ} (h : p < 196) (lt : j < (fileScan p).parts) :
    let s := fileScan p
    let a := s.clock j
    let b := s.clock (j+1)
    a < b ∧ Run (phase p) (b-a) (s.state j) (s.state (j+1)) ∧
    s.record p j = [p,j,a,b,b-a,phase p,793] ++ fields (s.state (j+1)) ∧
    ∀ i, a ≤ i → i < b → (localWords width)[i-start p]? = some 793 := by
  intro s a b
  have ok := file_valid p h
  obtain ⟨_,run,log⟩ := s.receipt ok p j lt
  refine ⟨s.increasing ok j,run,log,?_⟩
  intro i left right
  have low : lo p ≤ i := (Nat.le_add_right (lo p) (s.offset j)).trans left
  have mono : Monotone s.clock := (strictMono_nat_of_lt_succ (s.increasing ok)).monotone
  have upper := right.trans_le (mono (Nat.succ_le_of_lt lt))
  rw [(s.ends ok).2] at upper
  change i < lo p+(hi p-lo p) at upper
  have hit := prediction p (i-lo p) h (by omega)
  rwa [Nat.add_sub_of_le low] at hit

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Probes
