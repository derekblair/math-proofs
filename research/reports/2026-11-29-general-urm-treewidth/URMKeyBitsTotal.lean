import URMKeyBitsBudget
import URMSequentialGuard

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits
open Routing Assembly Sequential URMTreewidth
/-- Replace the unit collection counter by a gate allowance for all
key tests. Include the final lookup, one program string, an index walk
and the reads and OR gates for one initial requirement check. -/
theorem combined_bound {V : Type} [LinearOrder V] [Fintype V]
    (t B : ℕ) (td : NiceTD V) (f : Fin td.introEdges.card ≃ ↥td.introEdges)
    (len extra : ℕ) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let z := generate t B td f
    let D := td.nodeCount
    let b := t+1
    2*(outside td.introEdges).card + (keyGates t n td + Sequential.budget n m z.steps len extra) ≤
      2*(Fintype.card V * Fintype.card V) +
        ((D+1)*gateLimit b + Sequential.budget n m (D*3) len extra) *
          2^(attemptBits b + attemptBits b) := by
  intro m n z D b
  let q := 2^attemptBits b
  have pos : 1 ≤ q := by unfold q; positivity
  have small : states b ≤ q*q := (states_attempt_power b).trans
    (le_mul_of_one_le_right (Nat.zero_le q) pos)
  obtain ⟨size,tests,_⟩ := generate_cost t B td f len extra
  have stepsBound : z.steps ≤ D*3*q := by
    rw [Nat.mul_assoc]
    exact size.trans (Nat.mul_le_mul_left _ (writes_power b))
  have testsBound : (prepare t n td).tests ≤ D*(q*q) :=
    tests.trans (Nat.mul_le_mul_left D (Nat.mul_le_mul
      (attempts_power b) (states_attempt_power b)))
  have keys : keyGates t n td ≤ (D+1)*gateLimit b*(q*q) := by
    calc
      _ ≤ ((prepare t n td).tests + states b)*gateLimit b := keyGates_bound t n td
      _ ≤ (D*(q*q) + q*q)*gateLimit b :=
        Nat.mul_le_mul_right _ (Nat.add_le_add testsBound small)
      _ = _ := by ring
  have data : Sequential.budget n m z.steps len extra ≤
      Sequential.budget n m (D*3) len extra * (q*q) := by
    unfold Sequential.budget
    rw [add_mul]
    exact Nat.add_le_add (subtotal_scale n m len extra stepsBound pos)
      (transfers_scale n m len stepsBound pos)
  rw [pow_add,add_mul ((D+1)*gateLimit b)]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (outside_size td.introEdges))
    (Nat.add_le_add keys data)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.combined_bound
