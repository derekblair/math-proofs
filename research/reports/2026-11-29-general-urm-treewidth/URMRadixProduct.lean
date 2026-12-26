import URMRadixAdder

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit

def zero (n : ℕ) : Bus n := fun _ => false

theorem number_zero (n : ℕ) : number n (zero n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change bit false + 2 * number n (zero n) = 0
    rw [ih] <;> rfl

def mask (n : ℕ) (a : Bool) (x : Bus n) : Output (Bus n) :=
  ⟨fun i => a && x i,n⟩

theorem mask_spec (n : ℕ) (a : Bool) (x : Bus n) :
    number n (mask n a x).value = bit a * number n x := by
  cases a with
  | false =>
    have eq : (mask n false x).value = zero n := by funext i; simp [mask,zero]
    rw [eq,number_zero,show bit false = 0 from rfl,zero_mul]
  | true =>
    have eq : (mask n true x).value = x := by funext i; simp [mask]
    rw [eq,show bit true = 1 from rfl,one_mul]

/-- Evaluate the high multiplier bits first. Doubling uses an adder
as well, so no special shift operation is required. -/
def multiply (n : ℕ) (x : Bus n) : (r : ℕ) → Bus r → Output (Bus n)
  | 0, _ => ⟨zero n,0⟩
  | r+1, y =>
    let p := multiply n x r (fun i => y i.succ)
    let twice := add n p.value p.value
    let lo := mask n (y 0) x
    let out := add n twice.value lo.value
    ⟨out.value,p.gates + twice.gates + lo.gates + out.gates⟩

theorem multiply_gates (n : ℕ) (x : Bus n) (r : ℕ) (y : Bus r) :
    (multiply n x r y).gates = 11*n*r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have cost (a) : (mask n a x).gates = n := rfl
    simp only [multiply,ih,add_gates,cost]
    ring

theorem multiply_spec {R : Type} [CommRing R] (n : ℕ) (vanish : (2 : R)^n = 0)
    (x : Bus n) (r : ℕ) (y : Bus r) :
    (number n (multiply n x r y).value : R) = (number n x : R) * number r y := by
  induction r with
  | zero => simp [multiply,number_zero,number]
  | succ r ih =>
    simp only [multiply,add_spec n vanish,mask_spec,ih,number,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
    ring

abbrev width (m : ℕ) := (m+1)*(m+1)

def encode (m : ℕ) (v : Word m) := digits (width m) v.val

def decode (m : ℕ) (x : Bus (width m)) : Word m := (number (width m) x : Word m)

theorem decoded (m : ℕ) (v : Word m) : decode m (encode m v) = v := by
  letI : NeZero (modulus m) := ⟨(pow_pos (positive m) (m+1)).ne'⟩
  rw [decode,encode,number_digits _ _ (word_bound m v)]
  exact ZMod.natCast_zmod_val v

theorem vanish_word (m : ℕ) : (2 : Word m)^width m = 0 := by
  have h : ((2^((m+1)*(m+1)) : ℕ) : Word m) = 0 := by
    rw [← bits]
    exact ZMod.natCast_self _
  simpa only [Nat.cast_pow,Nat.cast_ofNat,width] using h

/-- Arbitrary input wires, including outputs of earlier circuits.
No conversion back to digits is required between operations. -/
theorem word_ops (m : ℕ) (x y : Bus (width m)) :
    let k := width m
    decode m (add k x y).value = decode m x + decode m y ∧
    (add k x y).gates = 5*k ∧
    decode m (multiply k x k y).value = decode m x * decode m y ∧
    (multiply k x k y).gates = 11*k*k :=
  ⟨add_spec _ (vanish_word m) x y,add_gates _ x y,
    multiply_spec _ (vanish_word m) x _ y,multiply_gates _ x _ y⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.number_zero
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.mask_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.multiply_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.multiply_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.decoded
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.vanish_word
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.word_ops
