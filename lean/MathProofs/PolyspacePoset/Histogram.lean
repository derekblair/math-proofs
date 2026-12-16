import MathProofs.PolyspacePoset.Banks

/-! The same bank traversal computes any histogram bin. A vector of
length n+1 includes the empty case and one harmless padding bin for n>0. -/

namespace PolyspacePoset

open Finset

variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]

def runIndex (labels : List α) (j : ℕ) : ℕ × ℕ × ℕ :=
  runBins labels fun b => if labels.toFinset.card - 1 - b = j then 1 else 0

def histogram (labels : List α) : Table labels.toFinset.card :=
  table labels.toFinset.card (fun j => (runIndex labels j).1)

theorem runIndex_correct (labels : List α) (j : ℕ) :
    (runIndex labels j).1 = jumpHistogram labels j :=
  (run_value ..).trans (aggregate_correct labels
    (fun b => if labels.toFinset.card - 1 - b = j then 1 else 0)).symm

theorem read_histogram (labels : List α) (j : ℕ) :
    entry (histogram labels) j = ((extensions labels.toFinset).filter fun w => jumps w = j).card := by
  by_cases h : j ≤ labels.toFinset.card
  · rw [histogram,entry_table h,runIndex_correct,histogram_correct]
  have e : ((extensions labels.toFinset).filter fun w => jumps w = j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨a,b⟩ := mem_filter.mp hw
    rw [jump_index a] at b
    omega
  simp [entry,e,h]

theorem sum_histogram (labels : List α) :
    ∑ j ∈ range (labels.toFinset.card+1), entry (histogram labels) j = exactCount labels := by
  simp only [read_histogram,exactCount_correct]
  have h (j : ℕ) : ((extensions labels.toFinset).filter fun w => jumps w = j).card =
      ∑ w ∈ extensions labels.toFinset, if jumps w = j then 1 else 0 := by simp
  simp only [h]
  rw [sum_comm]
  conv_rhs => rw [← Nat.mul_one (extensions labels.toFinset).card]
  apply sum_const_nat
  intro w hw
  have mem : jumps w ∈ range (labels.toFinset.card+1) := by
    rw [mem_range,jump_index hw]; omega
  simp [mem]

def occupied (labels : List α) : Finset ℕ :=
  (range (labels.toFinset.card+1)).filter fun j => 0 < entry (histogram labels) j

theorem occupied_iff {labels : List α} {j : ℕ} :
    j ∈ occupied labels ↔ ∃ w ∈ extensions labels.toFinset, jumps w = j := by
  rw [occupied,mem_filter,read_histogram,card_pos,mem_range]
  constructor
  · rintro ⟨_,w,hw⟩
    exact ⟨w,mem_filter.mp hw⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨by rw [jump_index hw]; omega,w,mem_filter.mpr ⟨hw,rfl⟩⟩

theorem minimum_occupied (labels : List α) : IsLeast (occupied labels : Set ℕ) (minimumJumps labels) := by
  refine ⟨occupied_iff.mpr (minimum_correct labels).1,?_⟩
  intro j hj
  obtain ⟨w,hw,rfl⟩ := occupied_iff.mp hj
  exact (minimum_correct labels).2 w hw

def histogramVisits (labels : List α) : ℕ :=
  ∑ j ∈ range (labels.toFinset.card+1), (runIndex labels j).2.1

theorem visits_bound (labels : List α) :
    let n := labels.toFinset.card
    (histogramVisits labels : ℚ) ≤ 5*(n+1 : ℚ)^8 * (24889/10000 : ℚ)^n := by
  intro n
  unfold histogramVisits
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ range (n+1), 5*(n+1 : ℚ)^7 * (24889/10000 : ℚ)^n :=
      sum_le_sum fun _ _ => run_bound labels _
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring

theorem count_and_jumps (labels : List α) :
    let P := labels.toFinset
    let n := P.card
    (∑ j ∈ range (n+1), entry (histogram labels) j) = (extensions P).card ∧
    (∀ j, entry (histogram labels) j = ((extensions P).filter fun w => jumps w = j).card) ∧
    IsLeast (occupied labels : Set ℕ) (minimumJumps labels) ∧
    (histogramVisits labels : ℚ) ≤ 5*(n+1 : ℚ)^8 * (24889/10000 : ℚ)^n ∧
    ∀ j, (runIndex labels j).2.2 ≤ peakBits n :=
  ⟨(sum_histogram labels).trans (exactCount_correct labels),read_histogram labels,
   minimum_occupied labels,visits_bound labels,fun _ => run_peak labels _⟩

end PolyspacePoset
