import URMRadixProduct
import URMRadixWork

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit
open URMChoice URMTreewidth

/-- The two comparison flags are external inputs to the residue circuit. -/
def combine (k : ℕ) (a b : Bool) (x y : Bus k) : Output (Bus k) :=
  let l := mask k a x
  let r := mask k b y
  let z := add k l.value r.value
  ⟨z.value,l.gates + r.gates + z.gates⟩

theorem combine_gates (k : ℕ) (a b : Bool) (x y : Bus k) :
    (combine k a b x y).gates = 7*k := by
  simp only [combine,add_gates,mask]
  omega

theorem gated (m : ℕ) (x : Bus (width m)) (w u : ℤ) :
    decode m (mask (width m) (decide (w = u)) x).value =
      atWeight (w,decode m x) u := by
  by_cases h : w = u <;> simp [decode,mask_spec,bit,atWeight,h]

theorem combine_spec (m : ℕ) (x y : Bus (width m)) (v w : ℤ) :
    decode m (combine (width m) (decide (v = max v w)) (decide (w = max v w)) x y).value =
      (best (v,decode m x) (w,decode m y)).2 := by
  have plus (l r : Bus (width m)) :
      decode m (add (width m) l r).value = decode m l + decode m r := (word_ops m l r).1
  simp only [combine,plus,gated,best]

/-- Charge the counted multiplier on both binds at a join and allow
an extra product for the local factor on every emission. The two
flags of each competition, the score operations and the final probe
are outside this residue budget. -/
def gates {b : ℕ} (m : ℕ) (t : Tree b) :=
  let k := width m
  let X := (base m : Word m)
  valueCost X (11*k*k) (7*k) t + (incoming (compile X t)).length * (11*k*k)

theorem gate_bound {b : ℕ} (m : ℕ) (t : Tree b) :
    let k := width m
    gates m t ≤ 2^attemptBits b * (33*k*k + 7*k) := by
  intro k
  let X := (base m : Word m)
  have cost := value_bound X (11*k*k) (7*k) t
  have rows := Nat.mul_le_mul_right (11*k*k) (incoming_length X t)
  refine (Nat.add_le_add cost rows).trans ?_
  rw [← mul_add,show 2*(11*k*k) + 7*k + 11*k*k = 33*k*k + 7*k by ring]
  exact Nat.mul_le_mul_right _ (attempts_power b)

theorem scheduled_gates {V : Type} [DecidableEq V] (a : Input V) (t : ℕ) (td : NiceTD V) :
    let m := td.introEdges.card
    let k := width m
    total (gates m) (instructions a t td) ≤
      td.nodeCount * (2^attemptBits (t+1) * (33*k*k + 7*k)) := by
  intro m k
  simpa only [instructions,schedule_nodes] using
    total_bound (gates m) (2^attemptBits (t+1) * (33*k*k + 7*k)) (gate_bound m) (instructions a t td)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.combine_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.gated
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.combine_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.gate_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.scheduled_gates
