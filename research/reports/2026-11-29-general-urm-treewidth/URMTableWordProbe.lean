import URMTableWordFrame
import URMTableProbe

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits
variable {b d : ℕ}

/-- Length alone suffices for termination. On malformed input the
counter can wrap, but no branch can extend the unread suffix. -/
theorem wordFixed_le (x : Bus d) (xs : List Bool) (s : ProbeState) :
    (wordFixed x xs s).value.1.length ≤ xs.length := by
  induction xs generalizing x s with
  | nil =>
    rw [wordFixed]
    cases h : (down x).value.2 <;> simp [h]
  | cons y ys ih =>
    rw [wordFixed]
    cases h : (down x).value.2 with
    | false => simp [h]
    | true =>
      simp only [h,if_true,if_pos (rfl : true = true)]
      exact (ih (down x).value.1 (probeBit s y)).trans (Nat.le_succ _)

theorem wordEdges_le (step x : Bus d) (xs : List Bool) (s : ProbeState) :
    (wordEdges step x xs s).value.1.length ≤ xs.length := by
  induction xs generalizing x s with
  | nil => exact le_rfl
  | cons y ys ih =>
    cases y with
    | false => exact (wordFixed_le x ys (probeBit s false)).trans (Nat.le_succ _)
    | true => exact (ih (CounterTape.low x step).value (probeBit s true)).trans (Nat.le_succ _)

theorem wordTags_le (start step : Bus d) (xs : List Bool) (s : ProbeState) :
    (wordTags start step xs s).value.1.length ≤ xs.length := by
  induction xs generalizing s with
  | nil => exact le_rfl
  | cons y ys ih =>
    cases y with
    | false => exact (wordEdges_le step start ys (probeBit s false)).trans (Nat.le_succ _)
    | true => exact (ih (probeBit s true)).trans (Nat.le_succ _)

/-- Keep the new control gates outside the comparison tally. -/
def wordProbe (b : ℕ) (key xs : List Bool) (a : Tally (List Bool)) : Output ProbeResult :=
  let p := wordFrame b xs ⟨key,[],false,true::a.value,0⟩
  ⟨finishRecord a p.value,p.gates⟩

theorem wordProbe_shorter (b : ℕ) (key xs : List Bool) (a : Tally (List Bool)) :
    (wordProbe b key xs a).value.rest.length < (true::xs).length := by
  change (wordFrame b xs ⟨key,[],false,true::a.value,0⟩).value.1.length < xs.length+1
  unfold wordFrame
  exact Nat.lt_succ_of_le (wordTags_le _ _ _ _)

theorem wordProbe_key (key : List Bool) (v : State b) (hv : Good v)
    (tail : List Bool) (a : Tally (List Bool)) :
    wordProbe b key (encodeKey v ++ tail) a =
      ⟨probeSpec key (encodeKey v) tail a,widthGates v⟩ := by
  rw [← probeRecord_key key v tail a]
  simp only [wordProbe,wordFrame_key v hv,probeRecord]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordFixed_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordEdges_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordTags_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordProbe_shorter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordProbe_key
