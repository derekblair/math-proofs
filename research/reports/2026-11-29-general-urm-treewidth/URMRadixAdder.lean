import URMRadixSolve

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit

/-- A bus is little endian. Wires, constants and fan-out are free.
The count charges one per two-input XOR, AND or OR gate. -/
abbrev Bus (n : ℕ) := Fin n → Bool

structure Output (α : Type) where
  value : α
  gates : ℕ

def bit (x : Bool) : ℕ := if x then 1 else 0

def number : (n : ℕ) → Bus n → ℕ
  | 0, _ => 0
  | n+1, x => bit (x 0) + 2 * number n (fun i => x i.succ)

def digits : (n : ℕ) → ℕ → Bus n
  | 0, _ => fun _ => false
  | n+1, d => Fin.cases (decide (d % 2 = 1)) (digits n (d / 2))

theorem number_digits (n d : ℕ) (h : d < 2^n) : number n (digits n d) = d := by
  induction n generalizing d with
  | zero => rw [pow_zero] at h; rw [number]; omega
  | succ n ih =>
    rw [pow_succ] at h
    have small : d / 2 < 2^n := by omega
    simp only [digits,number,Fin.cases_zero,Fin.cases_succ,ih _ small,bit,decide_eq_true_eq]
    split <;> omega

def cell (a b c : Bool) : Output (Bool × Bool) :=
  let p := Bool.xor a b
  ⟨(Bool.xor p c,(a && b) || (p && c)),5⟩

theorem cell_spec (a b c : Bool) :
    bit (cell a b c).value.1 + 2 * bit (cell a b c).value.2 = bit a + bit b + bit c := by
  cases a <;> cases b <;> cases c <;> decide

def ripple : (n : ℕ) → Bus n → Bus n → Bool → Output (Bus n × Bool)
  | 0, _, _, c => ⟨(fun _ => false,c),0⟩
  | n+1, x, y, c =>
    let lo := cell (x 0) (y 0) c
    let hi := ripple n (fun i => x i.succ) (fun i => y i.succ) lo.value.2
    ⟨(Fin.cases lo.value.1 hi.value.1,hi.value.2),lo.gates + hi.gates⟩

theorem ripple_spec (n : ℕ) (x y : Bus n) (c : Bool) :
    number n (ripple n x y c).value.1 + 2^n * bit (ripple n x y c).value.2 =
      number n x + number n y + bit c := by
  induction n generalizing c with
  | zero => simp [number,ripple]
  | succ n ih =>
    have lo := cell_spec (x 0) (y 0) c
    have hi := ih (fun i => x i.succ) (fun i => y i.succ) (cell (x 0) (y 0) c).value.2
    simp only [number,ripple,Fin.cases_zero,Fin.cases_succ]
    rw [pow_succ',mul_assoc 2 (2^n)]
    have eta (a : Bus n) : number n (fun i => a i) = number n a := rfl
    rw [eta (ripple n (fun i => x i.succ) (fun i => y i.succ) (cell (x 0) (y 0) c).value.2).value.1]
    omega

theorem ripple_gates (n : ℕ) (x y : Bus n) (c : Bool) :
    (ripple n x y c).gates = 5*n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [ripple,ih,cell,Nat.mul_succ,Nat.add_comm]

def add (n : ℕ) (x y : Bus n) : Output (Bus n) :=
  let z := ripple n x y false
  ⟨z.value.1,z.gates⟩

theorem add_gates (n : ℕ) (x y : Bus n) : (add n x y).gates = 5*n :=
  ripple_gates n x y false

theorem add_spec {R : Type} [CommRing R] (n : ℕ) (vanish : (2 : R)^n = 0)
    (x y : Bus n) :
    (number n (add n x y).value : R) = (number n x : R) + number n y := by
  have eq := congrArg (fun d : ℕ => (d : R)) (ripple_spec n x y false)
  simpa only [add,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,vanish,
    zero_mul,add_zero,show bit false = 0 from rfl,Nat.cast_zero] using eq

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.number_digits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.cell_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.ripple_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.ripple_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.add_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.add_spec
