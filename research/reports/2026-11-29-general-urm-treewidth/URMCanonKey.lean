import URMCanonSelect

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
open Finset
variable {b n m : ℕ}

/-- Only the dimensions enter the ordering of the constant bank. -/
def bank (b n m : ℕ) :=
  letI := RowOrder.order b n m
  (rows b n m).sort (· ≤ ·)

def normalize (b n m : ℕ) (z : Bus (rowWidth b n m)) : Output (Bus (rowWidth b n m)) :=
  let y := readRow b n m z
  let a := chooseBits (candidate y.value) (rowField b n m).bits (bank b n m)
  ⟨a.value,y.gates+a.gates⟩

def price (b n m : ℕ) :=
  readPrice b n m + Fintype.card (Row b n m) * (candidatePrice b n m + 3*rowWidth b n m)

theorem normalize_gates (b n m : ℕ) (z : Bus (rowWidth b n m)) :
    (normalize b n m z).gates = price b n m := by
  have len : (bank b n m).length = Fintype.card (Row b n m) := by
    letI := RowOrder.order b n m
    simp [bank,rows]
  have cost (y : Numbered b n m) :=
    chooseBits_gates (candidate y) (rowField b n m).bits _ (candidate_gates y) (bank b n m)
  simp only [normalize,price,cost,len,readRow,expand_gates]

theorem normalize_value (x : Row b n m) :
    (normalize b n m ((rowField b n m).bits x)).value =
      (rowField b n m).bits (canonical x) := by
  letI := RowOrder.order b n m
  simp only [normalize,readRow_spec]
  refine chooseBits_min (candidate (Summary.Bits.decode x)) (rowField b n m).bits
    (bank b n m) (canonical x) (pairwise_sort (rows b n m) (· ≤ ·)) ?_ ?_ ?_
  · simp [bank,rows]
  · exact (candidate_iff x _).mpr (min'_mem _ (presentations_nonempty x))
  · intro j h
    exact min'_le (presentations x) j ((candidate_iff x j).mp h)

/-- Tag the normalized payload with the two fixed dimensions. -/
def writeKey (b n m : ℕ) (z : Bus (rowWidth b n m)) : Output (List Bool) :=
  let y := normalize b n m z
  ⟨tag n (tag m (List.ofFn y.value)),y.gates⟩

theorem writeKey_spec (x : Row b n m) :
    writeKey b n m ((rowField b n m).bits x) = ⟨encodeKey (key x),price b n m⟩ := by
  simp only [writeKey,normalize_value,normalize_gates,key,encodeKey]

/-- This includes inactive slots, redundant orientations and arbitrary
rank gaps. No well-formedness hypothesis on the row is needed. -/
theorem same_output (x y : Row b n m) :
    (writeKey b n m ((rowField b n m).bits x)).value =
      (writeKey b n m ((rowField b n m).bits y)).value ↔
    sameKey (Summary.Bits.decode x) (Summary.Bits.decode y) = true := by
  have criterion : canonical x = canonical y ↔
      sameKey (Summary.Bits.decode x) (Summary.Bits.decode y) = true :=
    (canonical_eq x y).trans (sameKey_iff _ _).symm
  simp only [writeKey_spec,encodeKey,key]
  rw [← criterion]
  constructor
  · intro h
    have eq := (tag_inj _ _ _ _ (tag_inj _ _ _ _ h).2).2
    exact (rowField b n m).inj (List.ofFn_injective eq)
  · intro h
    rw [h]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.normalize_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.normalize_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.writeKey_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.same_output
