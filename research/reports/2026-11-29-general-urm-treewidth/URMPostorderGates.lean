import Mathlib

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
/-- One wire per output bit, free constants, routing and fanout.
The counter is a gate count for a fixed width, not Lean reduction time. -/
structure Block (α : Type) where
  bits : α
  gates : ℕ

variable {n : ℕ}

/-- Two XOR gates and three ANDs with two ORs per full adder. -/
def ripple (x y : BitVec n) : Block (BitVec n) :=
  ⟨(BitVec.adc x y false).2, 7*n⟩

theorem ripple_bits (x y : BitVec n) : (ripple x y).bits = x + y :=
  (BitVec.add_eq_adc _ x y).symm

/-- Complement the subtrahend, use carry out and compare the signs. -/
def leGate (x y : BitVec n) : Block Bool :=
  ⟨!((x.msb == y.msb).xor (BitVec.adc y (~~~x) true).1), 8*n + 4⟩

theorem leGate_bits (x y : BitVec n) :
    (leGate x y).bits = decide (x.toInt ≤ y.toInt) := by
  rw [← BitVec.sle_eq_decide, BitVec.sle_eq_carry]
  simp only [leGate, BitVec.adc_spec]

/-- Two carry comparisons and an AND. No arithmetic on key numbers. -/
def same (x y : BitVec n) : Block Bool :=
  ⟨(BitVec.adc y (~~~x) true).1 && (BitVec.adc x (~~~y) true).1, 16*n+1⟩

theorem same_bits (x y : BitVec n) : (same x y).bits = true ↔ x = y := by
  simp only [same, BitVec.adc_spec, ← BitVec.ule_eq_carry, Bool.and_eq_true]
  change (decide (x.toNat ≤ y.toNat) = true ∧ decide (y.toNat ≤ x.toNat) = true) ↔ _
  simp only [decide_eq_true_eq, ← le_antisymm_iff]
  exact BitVec.toNat_injective.eq_iff

/-- One AND per bit. -/
def mask (a : Bool) (x : BitVec n) : Block (BitVec n) :=
  ⟨if a then x else 0, n⟩

/-- Shifts by constants only rewire bits. Stage zero needs no adder. -/
def stages (x y : BitVec n) : ℕ → Block (BitVec n)
  | 0 => mask (y.getLsbD 0) x
  | i+1 =>
    let a := stages x y i
    let b := mask (y.getLsbD (i+1)) (x <<< (i+1))
    let s := ripple a.bits b.bits
    ⟨s.bits, a.gates + b.gates + s.gates⟩

theorem stages_eq (x y : BitVec n) (i : ℕ) :
    (stages x y i).bits = BitVec.mulRec x y i ∧
    (stages x y i).gates = n + i*(8*n) := by
  induction i with
  | zero => simp [stages, mask, BitVec.mulRec_zero_eq]
  | succ i ih =>
    constructor
    · simp only [stages, ripple_bits, ih.1, mask, BitVec.mulRec_succ_eq]
    · simp only [stages, ripple, mask, ih.2, Nat.succ_mul]
      omega

theorem stages_full (x y : BitVec (n+1)) :
    (stages x y n).bits = x*y := by
  rw [(stages_eq x y n).1, BitVec.mulRec_eq_mul_signExtend_setWidth]
  simp

/-- One sign bit beyond the strict magnitude bound. -/
theorem signed_read {z : ℤ} (h : z.natAbs < 2^n) :
    (z : BitVec (n+1)).toInt = z := by
  change (BitVec.ofInt (n+1) z).toInt = z
  have e : (2:ℤ)^n = ((2^n : ℕ) : ℤ) := by simp
  apply BitVec.toInt_ofInt_eq_self (by omega) <;> simp only [Nat.add_sub_cancel,e] <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.ripple_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.leGate_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.same_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.stages_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.stages_full
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.signed_read
