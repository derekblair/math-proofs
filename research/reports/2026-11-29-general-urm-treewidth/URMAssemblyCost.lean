import URMAssemblyStream
import URMAssemblyOrder

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
open Routing URMTreewidth

/-- Collection comparisons, written bits and evaluation gates remain
separate units. The sum is an envelope for these three counters only. -/
def subtotal (n m r len extra : ℕ) := tapeBits n m r + mapPrice n m r len extra

def linearPart (n m len : ℕ) :=
  2 + 2*(cellBits n m + m) +
    (len+1)*(priceP n m + priceA n m + 1 + muxPrice n m * (3*m+2))

def constantPart (n m len extra : ℕ) :=
  cellBits n m + m + (len+1)*muxPrice n m*m +
    len*(2*m + scalarPrice n m + 6*m + extra*(m+1))

theorem subtotal_eq (n m r len extra : ℕ) :
    subtotal n m r len extra =
      (1+(len+1)*muxPrice n m)*(r*r) + linearPart n m len*r + constantPart n m len extra := by
  rw [subtotal,tapeBits_eq,mapPrice,probePrice,Routing.price,linearPart,constantPart]
  ring

/-- Scaling the number of instructions by at most q scales all three
terms of the tape-plus-index price by at most q squared. -/
theorem subtotal_scale (n m len extra : ℕ) {r d q : ℕ} (h : r ≤ d*q) (pos : 1 ≤ q) :
    subtotal n m r len extra ≤ subtotal n m d len extra * (q*q) := by
  have qle : q ≤ q*q := le_mul_of_one_le_right (Nat.zero_le _) pos
  have lin : r ≤ d*(q*q) := h.trans (Nat.mul_le_mul_left d qle)
  have quad : r*r ≤ (d*d)*(q*q) := by
    calc
      _ ≤ (d*q)*(d*q) := Nat.mul_le_mul h h
      _ = _ := by ring
  have distribute (x y z : ℕ) : (x+y+z)*(q*q) = x*(q*q) + y*(q*q) + z*(q*q) := by ring
  rw [subtotal_eq,subtotal_eq,distribute]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_)
    (le_mul_of_one_le_right (Nat.zero_le _) (pos.trans qle))
  · rw [Nat.mul_assoc (1+(len+1)*muxPrice n m) (d*d)]
    exact Nat.mul_le_mul_left _ quad
  · rw [Nat.mul_assoc (linearPart n m len) d]
    exact Nat.mul_le_mul_left _ lin

theorem states_attempt_power (b : ℕ) : states b ≤ 2^attemptBits b := by
  exact (states_power b).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right (stateBits b)
      (stateBits b + branchBits b)))

variable {V : Type} [LinearOrder V] [Fintype V]

/-- Even the two selector banks at every instruction, repeated for
each indexing decision, fit the square of the attempt bound.
No tree-validity assumption is needed for these resource estimates. -/
theorem generate_cost (t B : ℕ) (td : NiceTD V) (f : Fin td.introEdges.card ≃ ↥td.introEdges)
    (len extra : ℕ) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let z := generate t B td f
    let D := td.nodeCount
    let b := t+1
    z.steps ≤ D * writes b ∧
    z.tests ≤ D * (attempts b * states b) ∧
    z.tests + subtotal n m z.steps len extra ≤
      (D + subtotal n m (D*3) len extra) * 2^(attemptBits b + attemptBits b) := by
  intro m n z D b
  obtain ⟨size,tests,_⟩ := prepare_spec t n td
  refine ⟨size,tests,?_⟩
  let q := 2^attemptBits b
  have small : z.steps ≤ D*3*q := by
    rw [Nat.mul_assoc]
    exact size.trans (Nat.mul_le_mul_left _ (writes_power b))
  rw [pow_add,add_mul D (subtotal n m (D*3) len extra)]
  exact Nat.add_le_add
    (tests.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (attempts_power b) (states_attempt_power b))))
    (subtotal_scale n m len extra small (by unfold q; exact Nat.succ_le_of_lt (by positivity)))

theorem generate_gates (t B : ℕ) (td : NiceTD V) (f : Fin td.introEdges.card ≃ ↥td.introEdges) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let z := generate t B td f
    let L := td.nodeCount * writes (t+1)
    tapeBits n m z.steps ≤ tapeBits n m L ∧
    ∀ x, (evalBits n m z.steps z.bits x).gates ≤ Routing.price n m L ∧
      ∀ (k : Bus (m+1)) (es : List (Fin m)) (q d : Bus m),
      let u := indexing n m z.steps z.bits x k es q d
      (∀ i, (u.down i).gates ≤ mapPrice n m L es.length 9) ∧
      (∀ M, (u.up M).gates ≤ mapPrice n m L es.length 6) := by
  intro m n z L
  have le : z.steps ≤ L := (generate_cost t B td f 0 0).1
  obtain ⟨size,cost⟩ := resources_mono n m le
  refine ⟨size,fun x => ⟨(evalBits_gates n m z.steps z.bits x).le.trans cost,?_⟩⟩
  intro k es q d u
  obtain ⟨down,up⟩ := indexing_gates n m z.steps z.bits x k es q d
  exact ⟨fun i => (down i).le.trans (mapPrice_mono _ _ _ _ le),
    fun M => (up M).le.trans (mapPrice_mono _ _ _ _ le)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.subtotal_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.subtotal_scale
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.states_attempt_power
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.generate_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.generate_gates
