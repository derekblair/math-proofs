import URMProducerSchedule

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
open KeyBits KeyBits.Canon Assembly URMTreewidth Dense

variable {b : ℕ}

def perLayer (b : ℕ) :=
  (factor b + gateLimit b) * 2^(attemptBits b + attemptBits b)

/-- The producer does a second collection, without references or a
root lookup. Its key costs are additional to those of the linker. -/
theorem layer_cost (m : ℕ) (c : Tree b) :
    localCost m c ≤ perLayer b := by
  let X := (base m : Word m)
  have probes : collectionTests X c ≤ 2^(attemptBits b + attemptBits b) := by
    rw [pow_add]
    exact (collection_bound X c).trans (Nat.mul_le_mul (attempts_power b) (states_attempt_power b))
  have scan : nodeGates m c ≤ gateLimit b * 2^(attemptBits b + attemptBits b) := by
    rw [mul_comm]
    exact (collect_bound _ (incoming_good X c)).trans (Nat.mul_le_mul_right _ probes)
  rw [perLayer,add_mul]
  exact Nat.add_le_add (node_bound m c) scan

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ}

def producerLimit (t : ℕ) (td : NiceTD V) :=
  td.nodeCount * perLayer (t+1) + td.nodeCount * (12*(vertexLog V+1))

theorem producer_bounds (n m : ℕ) (td : NiceTD V) (f : V → Fin (t+1)) :
    let z := produceGroups n m (outline td f)
    z.gates ≤ producerLimit t td ∧ z.visits ≤ td.nodeCount * 2^attemptBits (t+1) := by
  let c := schedule (unrestricted V) td f
  have nodes : total (fun _ => 1) c = td.nodeCount := schedule_nodes (unrestricted V) td f
  have cost := total_bound (localCost m) (perLayer (t+1)) (layer_cost m) c
  have visits := visits_bound (base m : Word m) c
  rw [nodes] at cost visits
  have len : (endpoints td).length ≤ td.nodeCount := by
    have eq := congrArg List.length (endpoints_map td)
    rw [List.length_map] at eq
    exact eq.le.trans (occurrences_length td)
  rw [schedule_spec]
  exact ⟨Nat.add_le_add cost (Nat.mul_le_mul_right _ len),
    visits.trans (Nat.mul_le_mul_left _ (attempts_power (t+1)))⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.layer_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.producer_bounds
