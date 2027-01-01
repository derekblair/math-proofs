import HasseFinalLedger

/-! Relate the arithmetic prediction to the ordered stack operations.
The successful packet test includes the literal words at the end of
each rewind. No constancy assumption on a whole rewind is made. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.FinalScan
open HasseVertexCoverFPT (Input)
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def digit (k i : ℕ) : Bool :=
  if i < pivot k then false else operand.testBit (8414-(i-pivot k))

theorem prediction (k i : ℕ) (right : i < hi k) :
    Interior.predictSplit (pivot k) 793 (suffix k) i =
      if digit k i then 923 else 793 := by
  have split (cut stop value : ℕ) (lt : i < stop) :
      Interior.predictSplit cut 793 ((List.range (stop-cut)).map fun j =>
        if value.testBit (8414-j) then 923 else 793) i =
        (if (if i < cut then false else value.testBit (8414-(i-cut))) then 923 else 793) := by
    by_cases hit : i < cut
    · rewrite [Interior.predictSplit,ite_eq_left hit,ite_eq_left hit]; rfl
    · have bound : i-cut < (List.range (stop-cut)).length := by
        rw [List.length_range]
        exact Nat.sub_lt_sub_right (not_lt.mp hit) lt
      rewrite [Interior.predictSplit,ite_eq_right hit,ite_eq_right hit,List.getElem?_map,
        List.getElem?_eq_getElem bound,List.getElem_range]; rfl
  exact split (pivot k) (hi k) operand right

/-- The nonzero divisor case reads one and zero and pushes one
and zero. The four action digits determine their order. -/
theorem compiled {I : Input} {xs : Issued.Ranges} {rows : List GapPackets.Receipt}
    {n k i : ℕ} (eq : rows.map GapPackets.decode = xs.map (GapPackets.reference I))
    (le : n ≤ 4) (ok : accepts n rows = true) (lt : k < n)
    (left : lo k ≤ i) (right : i < hi k) (depth : ℕ) :
    ∃ x, inspectAt I depth i = some x ∧ CompiledAt I i x ∧
      x.code = (if digit k i then 923 else 793) ∧
      x.result.2.2.map Prod.snd =
        (if digit k i then [2,1,4,3] else [1,1,3,3]) := by
  have word := (Tandem.check_interval I depth depth _ _ _).mp
    (accepted eq le ok k lt depth depth).2 i left right
  rw [prediction k i right] at word
  have bound := (List.getElem?_eq_some_iff.mp word).1
  rw [(capture_all I).2] at bound
  obtain ⟨x,hit,step,actual⟩ := inspect_compiled I depth i bound
  have code := Option.some.inj (actual.symm.trans word)
  refine ⟨x,hit,step,code,?_⟩
  have rev : (x.result.2.2.map Prod.snd).reverse =
      (if digit k i then [2,1,4,3] else [1,1,3,3] : List (Fin 5)).reverse := by
    apply Replay.Actions.number_injective
    cases h : digit k i <;> rw [h] at code <;> exact code
  simpa only [List.reverse_reverse] using congrArg List.reverse rev

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.FinalScan
