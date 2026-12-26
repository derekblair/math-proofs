import URMRadixGates

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit

/-- An (n+1)-bit unsigned bus represents its ordinary value minus
the bias 2^n. Thus unsigned order compares signed objectives. -/
def score (n : ℕ) (x : Bus (n+1)) : ℤ :=
  (number (n+1) x : ℤ) - ((2^n : ℕ) : ℤ)

def biased (n : ℕ) (z : ℤ) : Bus (n+1) :=
  digits (n+1) (z + ((2^n : ℕ) : ℤ)).toNat

theorem score_biased (n : ℕ) (z : ℤ) (hz : z.natAbs < 2^n) :
    score n (biased n z) = z := by
  have small : (z + ((2^n : ℕ) : ℤ)).toNat < 2^(n+1) := by rw [pow_succ']; omega
  rw [score,biased,number_digits _ _ small]
  omega

theorem number_lt (s : ℕ) (x : Bus s) : number s x < 2^s := by
  induction s with
  | zero => exact Nat.zero_lt_one
  | succ s ih =>
    have hi := ih (fun i => x i.succ)
    have lo : bit (x 0) ≤ 1 := by cases x 0 <;> decide
    rw [number,pow_succ']
    omega

def invert (s : ℕ) (x : Bus s) : Output (Bus s) :=
  ⟨fun i => Bool.xor (x i) true,s⟩

theorem invert_spec (s : ℕ) (x : Bus s) :
    number s (invert s x).value + number s x + 1 = 2^s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hi := ih (fun i => x i.succ)
    have lo : bit (Bool.xor (x 0) true) + bit (x 0) = 1 := by cases x 0 <;> decide
    rw [pow_succ']
    change bit (Bool.xor (x 0) true) + 2 * number s (invert s (fun i => x i.succ)).value +
      (bit (x 0) + 2 * number s (fun i => x i.succ)) + 1 = _
    omega

/-- The carry of x + complement(y) + 1 includes equality. -/
def wins (n : ℕ) (x y : Bus (n+1)) : Output Bool :=
  let z := invert (n+1) y
  let c := ripple (n+1) x z.value true
  ⟨c.value.2,z.gates + c.gates⟩

theorem wins_gates (n : ℕ) (x y : Bus (n+1)) : (wins n x y).gates = 6*(n+1) := by
  simp only [wins,ripple_gates,invert]
  omega

theorem wins_spec (n : ℕ) (x y : Bus (n+1)) :
    (wins n x y).value = decide (score n x = max (score n x) (score n y)) := by
  let r := ripple (n+1) x (invert (n+1) y).value true
  have h : number (n+1) r.value.1 + 2^(n+1) * bit r.value.2 =
      number (n+1) x + number (n+1) (invert (n+1) y).value + 1 :=
    ripple_spec (n+1) x (invert (n+1) y).value true
  have inv := invert_spec (n+1) y
  have low := number_lt (n+1) r.value.1
  change r.value.2 = _
  cases e : r.value.2 with
  | false =>
    rw [e,show bit false = 0 from rfl,mul_zero] at h
    have lt : score n x < score n y := by unfold score; omega
    rw [max_eq_right lt.le] <;> simp [lt.ne]
  | true =>
    rw [e,show bit true = 1 from rfl,mul_one] at h
    have le : score n y ≤ score n x := by unfold score; omega
    rw [max_eq_left le] <;> simp

def selectBus (s : ℕ) (a : Bool) (x y : Bus s) : Output (Bus s) :=
  ⟨fun i => Bool.xor (y i) (a && Bool.xor (x i) (y i)),3*s⟩

theorem selectBus_spec (s : ℕ) (a : Bool) (x y : Bus s) :
    (selectBus s a x y).value = if a then x else y := by
  funext i
  change Bool.xor (y i) (a && Bool.xor (x i) (y i)) = (if a then x else y) i
  cases a <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    cases x i <;> cases y i <;> rfl

theorem maximum_score (n : ℕ) (x y : Bus (n+1)) :
    score n (selectBus (n+1) (wins n x y).value x y).value =
      max (score n x) (score n y) := by
  rw [selectBus_spec,wins_spec]
  rcases le_or_gt (score n y) (score n x) with h|h
  · rw [max_eq_left h] <;> simp
  · rw [max_eq_right h.le] <;> simp [h.ne]

theorem add_range (s : ℕ) (x y : Bus s) :
    number s x + number s y = number s (add s x y).value ∨
    number s x + number s y = number s (add s x y).value + 2^s := by
  have h := ripple_spec s x y false
  rw [show bit false = 0 from rfl,add_zero] at h
  unfold add
  cases e : (ripple s x y false).value.2 with
  | false =>
    rw [e,show bit false = 0 from rfl,mul_zero,add_zero] at h
    exact .inl h.symm
  | true =>
    rw [e,show bit true = 1 from rfl,mul_one] at h
    exact .inr h.symm

/-- Restore a single bias by adding 2^n once more modulo 2^(n+1).
Both additions are counted, including the one with constant input. -/
def scoreSum (n : ℕ) (x y : Bus (n+1)) : Output (Bus (n+1)) :=
  let z := add (n+1) x y
  let out := add (n+1) z.value (digits (n+1) (2^n))
  ⟨out.value,z.gates + out.gates⟩

theorem scoreSum_gates (n : ℕ) (x y : Bus (n+1)) :
    (scoreSum n x y).gates = 10*(n+1) := by
  simp only [scoreSum,add_gates]
  omega

theorem scoreSum_spec (n : ℕ) (x y : Bus (n+1))
    (h : (score n x + score n y).natAbs < 2^n) :
    score n (scoreSum n x y).value = score n x + score n y := by
  have small : (2 : ℕ)^n < 2^(n+1) := by
    have pos : 0 < (2 : ℕ)^n := by positivity
    rw [pow_succ']
    omega
  have first := add_range (n+1) x y
  have last := add_range (n+1) (add (n+1) x y).value (digits (n+1) (2^n))
  rw [number_digits _ _ small] at last
  have limit := number_lt (n+1) (scoreSum n x y).value
  unfold score at h ⊢
  simp only [scoreSum,pow_succ'] at first last limit ⊢
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.score_biased
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.number_lt
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.invert_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.wins_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.wins_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.selectBus_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.maximum_score
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.add_range
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.scoreSum_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.scoreSum_spec
