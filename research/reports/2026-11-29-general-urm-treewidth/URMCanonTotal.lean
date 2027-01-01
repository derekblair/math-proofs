import URMCanonCost
import URMCanonNode

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
open URMChoice URMTreewidth Assembly Sequential
variable {b : ℕ} {V : Type} [LinearOrder V] [Fintype V]

/-- Price every raw payload, even a carried row of an introduction.
The root query is charged for its own copy of the initial key. -/
def nodeCost (m : ℕ) (t : Tree b) :=
  ((rawRows (base m : Word m) t).map (fun p => (render (payload p.1)).gates)).sum

def keyBuild (t : ℕ) (td : NiceTD V) :=
  total (nodeCost td.introEdges.card) (instructions (unrestricted V) t td) + price (t+1) 0 0

theorem node_bound (m : ℕ) (t : Tree b) :
    nodeCost m t ≤ factor b * 2^(attemptBits b + attemptBits b) := by
  let X := (base m : Word m)
  have cap (u : State b) (hu : Good u) : costOf u ≤ factor b * 2^attemptBits b :=
    price_bound hu.2.1 hu.2.2.1
  rw [nodeCost,incoming_gates]
  apply (charge_le _ _ _ (incoming_good X t) cap).trans
  apply (Nat.mul_le_mul_right _ ((incoming_length X t).trans (attempts_power b))).trans
  rw [pow_add]
  exact le_of_eq (by ring)

theorem build_bound (t : ℕ) (td : NiceTD V) :
    let b := t+1
    keyBuild t td ≤ (td.nodeCount+1)*factor b * 2^(attemptBits b + attemptBits b) := by
  intro b
  let c := factor b * 2^(attemptBits b + attemptBits b)
  have steps : total (nodeCost td.introEdges.card) (instructions (unrestricted V) t td) ≤
      td.nodeCount * c := by
    simpa only [instructions,schedule_nodes] using
      total_bound (nodeCost td.introEdges.card) c (node_bound td.introEdges.card)
        (instructions (unrestricted V) t td)
  have root : price b 0 0 ≤ c :=
    (price_bound (Nat.zero_le (3*b)) (Nat.zero_le (3*b))).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _)))
  apply (Nat.add_le_add steps root).trans
  unfold c
  exact le_of_eq (by ring)

/-- The same doubled exponent pays for the entire canonical key
search as well as comparisons, tape, index gates and measured list
transfers. This does not price production of the raw payloads. -/
theorem combined (t B : ℕ) (td : NiceTD V)
    (f : Fin td.introEdges.card ≃ ↥td.introEdges) (len extra : ℕ) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let z := generate t B td f
    let D := td.nodeCount
    let b := t+1
    keyBuild t td + (2*(outside td.introEdges).card +
      (keyGates t n td + Sequential.budget n m z.steps len extra)) ≤
      2*(Fintype.card V * Fintype.card V) +
        ((D+1)*(factor b + gateLimit b) + Sequential.budget n m (D*3) len extra) *
          2^(attemptBits b + attemptBits b) := by
  intro m n z D b
  apply (Nat.add_le_add (build_bound t td) (combined_bound t B td f len extra)).trans
  dsimp only [D,b,n,m]
  exact le_of_eq (by ring)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.node_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.build_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.combined
