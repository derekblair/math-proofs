import URMSelectorStream

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector
open Assembly KeyBits URMTreewidth

/-- All instructions, including the output pin, use one register
address width determined before constructing the program. -/
def addrWidth (D b : ℕ) := Nat.log 2 (D*3) + 1 + attemptBits b

theorem capacity (D b : ℕ) : D*3*2^attemptBits b ≤ 2^addrWidth D b := by
  rw [addrWidth,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (D*3)).le

theorem cost_scale (w h m : ℕ) {r d q : ℕ} (size : r ≤ d*q) (pos : 1 ≤ q) :
    cost w h m r ≤ cost w h m d * (q*q) := by
  have le : q ≤ q*q := le_mul_of_one_le_right (Nat.zero_le _) pos
  have lin : 2*r+1 ≤ (2*d+1)*(q*q) := by
    calc
      _ ≤ 2*(d*(q*q)) + q*q :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 (size.trans (Nat.mul_le_mul_left d le)))
          (pos.trans le)
      _ = _ := by ring
  have quad : r*r ≤ d*d*(q*q) := by
    calc
      _ ≤ d*q*(d*q) := Nat.mul_le_mul size size
      _ = _ := by ring
  calc
    cost w h m r ≤ (2*d+1)*(q*q)*m*(2*w+2) + d*d*(q*q)*(2*h+2) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right m lin))
        (Nat.mul_le_mul_right _ quad)
    _ = _ := by unfold cost; ring

variable {V : Type} [LinearOrder V] [Fintype V] {w : ℕ}

theorem prepare_length (t n : ℕ) (td : NiceTD V) :
    (prepare t n td).machine.length ≤ td.nodeCount*3*2^attemptBits (t+1) := by
  rw [Nat.mul_assoc]
  exact (prepare_spec t n td).1.trans (Nat.mul_le_mul_left _ (writes_power (t+1)))

/-- Supply the forward edge codes and binary operands of the
prepared machine. Rebuilding all selectors gives the evaluator's
actual program string, with a gate count independent of the data. -/
theorem generate_spec (t B : ℕ) (td : NiceTD V)
    (f : Fin td.introEdges.card ≃ ↥td.introEdges) (p : BitField (Sym2 V) w) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let z := generate t B td f
    let D := td.nodeCount
    let b := t+1
    let h := addrWidth D b
    emit h (fun i => p.bits (edgeArray f i)) (image h p (prepare t n td).machine) =
      ⟨List.ofFn z.bits,cost w h m z.steps⟩ := by
  intro m n z D b h
  have fit : (prepare t n td).machine.length ≤ 2^h :=
    (prepare_length t n td).trans (capacity D b)
  rw [emit_spec h p (edgeArray f) (prepare t n td).machine fit,serialize_eq]
  <;> rfl

theorem generate_bound (t B : ℕ) (td : NiceTD V)
    (f : Fin td.introEdges.card ≃ ↥td.introEdges) (w : ℕ) :
    let m := td.introEdges.card
    let z := generate t B td f
    let D := td.nodeCount
    let b := t+1
    let h := addrWidth D b
    cost w h m z.steps ≤ cost w h m (D*3) * 2^(attemptBits b + attemptBits b) := by
  intro m z D b h
  rw [pow_add]
  exact cost_scale w h m (prepare_length t (Nat.log 2 m + 1 + B) td)
    (Nat.succ_le_of_lt (by positivity))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.capacity
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.cost_scale
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.prepare_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.generate_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.generate_bound
