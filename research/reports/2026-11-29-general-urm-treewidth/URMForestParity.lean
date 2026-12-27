import URMForestNumbered

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset

/-- The integer interpretation of one sign bit. -/
def polarity (x : Bool) : ℤ := if x then -1 else 1

theorem polarity_xor (x y : Bool) :
    polarity (Bool.xor x y) = polarity x * polarity y := by
  cases x <;> cases y <;> decide

def parityChain (f : ℕ → Output Bool) : ℕ → Output Bool
  | 0 => ⟨false,0⟩
  | n+1 =>
    let a := parityChain f n
    let h := f n
    ⟨Bool.xor a.value h.value,a.gates+(h.gates+1)⟩

theorem parityChain_gates (f : ℕ → Output Bool) (c : ℕ) (h : ∀ k, (f k).gates = c)
    (n : ℕ) : (parityChain f n).gates = n*(c+1) := by
  induction n with
  | zero => simp [parityChain]
  | succ n ih => simp only [parityChain,ih,h,Nat.succ_mul]

/-- Each index contributes once, regardless of how many wires made
its predicate true. The unused part of the universe may be arbitrary. -/
theorem parityChain_spec (s : Finset ℕ) (f : ℕ → Output Bool) (n : ℕ)
    (h : ∀ k < n, (f k).value = true ↔ k ∈ s) :
    polarity (parityChain f n).value = (-1 : ℤ)^(range n ∩ s).card := by
  induction n with
  | zero => simp [parityChain,polarity]
  | succ n ih =>
    have prev := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have last := h n (Nat.lt_succ_self n)
    change polarity (Bool.xor (parityChain f n).value (f n).value) = _
    rw [polarity_xor,prev]
    by_cases hit : n ∈ s
    · have more : range (n+1) ∩ s = insert n (range n ∩ s) := by
        ext k
        rw [range_succ,mem_inter,mem_insert,mem_insert,mem_inter]
        by_cases eq : k = n
        · simp [eq,hit]
        · simp [eq]
      have fresh : n ∉ range n ∩ s := by simp
      rw [more,card_insert_of_notMem fresh,pow_succ,last.mpr hit] <;> rfl
    · have same : range (n+1) ∩ s = range n ∩ s := by
        ext k
        rw [range_succ,mem_inter,mem_insert,mem_inter]
        by_cases eq : k = n
        · simp [eq,hit]
        · simp [eq]
      have miss : (f n).value ≠ true := mt last.mp hit
      rw [same]
      simp only [polarity,if_neg miss,mul_one]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.polarity_xor
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.parityChain_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.parityChain_spec
