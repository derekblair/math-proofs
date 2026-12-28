import URMSerialFork

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
theorem zero_fork {d : ℕ} (x : Bus d) :
    fork (fun _ _ => false) (List.ofFn x) =
      ⟨List.ofFn x,List.ofFn (zero d),forkFee d⟩ := by
  have h : image (fun _ _ => false) (List.ofFn x) = List.ofFn (zero d) := by
    induction d with
    | zero => simp [image]
    | succ d ih =>
      simp only [List.ofFn_succ,image,ih]
      <;> rfl
  rw [fork_eq,h,List.length_ofFn]

/-- The last bit is the only one whose tail is empty. No word
of powers or digit decomposition is supplied to the implementation. -/
theorem high_bit (n : ℕ) (x : Bus (n+1)) :
    image (fun last _ => last) (List.ofFn x) = List.ofFn (digits (n+1) (2^n)) := by
  induction n with
  | zero => simp [digits,image,List.ofFn_succ]
  | succ n ih =>
    have low : decide ((2:ℕ)^(n+1) % 2 = 1) = false := by
      rw [pow_succ]
      simp
    have half : (2:ℕ)^(n+1) / 2 = 2^n := by rw [pow_succ]; omega
    have tail : (List.ofFn (fun i : Fin (n+1) => x i.succ)).isEmpty = false := by
      rw [List.ofFn_succ] <;> rfl
    rw [List.ofFn_succ,image,tail,ih]
    conv =>
      rhs
      rw [List.ofFn_succ,digits,Fin.cases_zero,low,half]
    <;> simp only [Fin.cases_succ]

theorem bias_fork {n : ℕ} (x : Bus (n+1)) :
    fork (fun last _ => last) (List.ofFn x) =
      ⟨List.ofFn x,List.ofFn (digits (n+1) (2^n)),forkFee (n+1)⟩ := by
  rw [fork_eq,high_bit,List.length_ofFn]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.zero_fork
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.high_bit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.bias_fork
