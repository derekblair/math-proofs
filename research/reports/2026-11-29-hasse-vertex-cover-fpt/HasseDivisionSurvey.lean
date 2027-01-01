import HasseDivisionLanes
import HasseGapConstant

/-! Compare a grouped frequency with the bit checker's exact address
space. The claim concerns the word at every scheduled pair of bits.
It makes no assumption about execution of the native checker. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
open HasseVertexCoverFPT Replay.Batch GapFrequency
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input} {stop k : ℕ} {xs : Issued.Ranges} {keys : List ℕ}

theorem slices_iff (h : k < 49) (key : 793 ∈ keys) (depth a b : ℕ)
    (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop xs)
    (hole : (left k,right k) ∈ xs) :
    (∃ row, ((left k,right k),row) ∈ (survey I keys depth stop xs).2 ∧
      (793,right k-left k) ∈ row) ↔
    Tandem.checkRanges I a b (fun _ => 793) (Tandem.adjacent (cut k) 32) = true := by
  obtain ⟨lo,hi⟩ := endpoints k h
  rw [constant_iff key depth a b fits order hole,Tandem.check_adjacent _ _ _ _ (increasing k),lo,hi]

/-- Either test can reject a wrong word, even on a short final vector.
The inspection depth is independent of the frequency sweep. -/
theorem pairs_iff (h : k < 49) (key : 793 ∈ keys) (depth lookup : ℕ)
    (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop xs)
    (hole : (left k,right k) ∈ xs) :
    (∃ row, ((left k,right k),row) ∈ (survey I keys depth stop xs).2 ∧
      (793,right k-left k) ∈ row) ↔
    ∀ i, (∃! lane, ReadsPair k i lane) → ∃ x,
      inspectAt I lookup i = some x ∧ CompiledAt I i x ∧ x.code = 793 := by
  rw [constant_iff key depth 0 0 fits order hole,Tandem.check_interval]
  have bound := (order.bounds hole).2.2.trans fits
  constructor
  · intro all i hit
    obtain ⟨lo,hi⟩ := (pair_iff k i h).mp hit
    obtain ⟨x,found,step,code⟩ := inspect_compiled I lookup i (hi.trans_le bound)
    exact ⟨x,found,step,Option.some.inj (code.symm.trans (all i lo hi))⟩
  · intro all i lo hi
    obtain ⟨x,found,_,code⟩ := all i ((pair_iff k i h).mpr ⟨lo,hi⟩)
    obtain ⟨y,other,_,word⟩ := inspect_compiled I lookup i (hi.trans_le bound)
    rw [← code,Option.some.inj (found.symm.trans other),word]

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
