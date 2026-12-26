import URMCanonOrbit

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
variable {α : Type} {w : ℕ}

/-- One switch per candidate bit. Apply the switch after the tail
so that the first hit in the list has priority. -/
def chooseBits (test : α → Output Bool) (emit : α → Bus w) : List α → Output (Bus w)
  | [] => ⟨zero w,0⟩
  | a::xs =>
    let t := chooseBits test emit xs
    let h := test a
    let z := selectBus w h.value (emit a) t.value
    ⟨z.value,t.gates + (h.gates + z.gates)⟩

theorem chooseBits_gates (test : α → Output Bool) (emit : α → Bus w)
    (c : ℕ) (cost : ∀ a, (test a).gates = c) (xs : List α) :
    (chooseBits test emit xs).gates = xs.length*(c+3*w) := by
  induction xs with
  | nil => simp [chooseBits]
  | cons a xs ih => simp only [chooseBits,selectBus,ih,cost,List.length_cons,Nat.succ_mul]

theorem chooseBits_min [LinearOrder α] (test : α → Output Bool) (emit : α → Bus w)
    (xs : List α) (a : α) (order : xs.Pairwise (· ≤ ·)) (mem : a ∈ xs)
    (yes : (test a).value = true) (least : ∀ j, (test j).value = true → a ≤ j) :
    (chooseBits test emit xs).value = emit a := by
  induction xs with
  | nil => simp at mem
  | cons j xs ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp order
    simp only [chooseBits,selectBus_spec]
    rcases List.mem_cons.mp mem with eq|inside
    · subst j
      rw [if_pos yes]
    · by_cases h : (test j).value = true
      · rw [if_pos h,le_antisymm (before a inside) (least j h)]
      · rw [if_neg h]
        exact ih tail inside

variable {b n m : ℕ}

/-- Each candidate is a constant raw row, never a precomputed
canonical label. Charge its decoder once for all renamings. -/
def candidate (y : Numbered b n m) (x : Row b n m) : Output Bool :=
  let v := readRow b n m ((rowField b n m).bits x)
  let h := orbitTest v.value y
  ⟨h.value,v.gates+h.gates⟩

def candidatePrice (b n m : ℕ) :=
  readPrice b n m + Fintype.card (Renaming n m) * (trialPrice b n m+1)

theorem candidate_gates (y : Numbered b n m) (x : Row b n m) :
    (candidate y x).gates = candidatePrice b n m := by
  simp only [candidate,readRow_spec,orbitTest_gates,candidatePrice]

theorem candidate_iff (y x : Row b n m) :
    (candidate (Summary.Bits.decode y) x).value = true ↔ x ∈ presentations y := by
  simp only [candidate,readRow_spec,orbitTest_iff,presentations,rows,Finset.mem_filter,
    Finset.mem_univ,true_and]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.chooseBits_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.chooseBits_min
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.candidate_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.candidate_iff
