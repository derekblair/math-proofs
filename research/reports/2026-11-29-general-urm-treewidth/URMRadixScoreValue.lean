import URMRadixScore

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit
open URMChoice URMTreewidth

structure Wires (n m : ℕ) where
  objective : Bus (n+1)
  residue : Bus (width m)

variable {n m : ℕ}

def loadValue (n : ℕ) (v : Value (Word m)) : Wires n m :=
  ⟨biased n v.1,encode m v.2⟩

def readValue (x : Wires n m) : Value (Word m) :=
  (score n x.objective,decode m x.residue)

theorem load_spec (n : ℕ) (v : Value (Word m)) (h : v.1.natAbs < 2^n) :
    readValue (loadValue n v) = v :=
  Prod.ext (score_biased n v.1 h) (decoded m v.2)

def productValue (x y : Wires n m) : Output (Wires n m) :=
  let a := scoreSum n x.objective y.objective
  let b := multiply (width m) x.residue (width m) y.residue
  ⟨⟨a.value,b.value⟩,a.gates + b.gates⟩

theorem productValue_spec (x y : Wires n m)
    (h : ((readValue x).1 + (readValue y).1).natAbs < 2^n) :
    readValue (productValue x y).value = times (readValue x) (readValue y) :=
  Prod.ext (scoreSum_spec n x.objective y.objective h) (word_ops m x.residue y.residue).2.2.1

theorem productValue_gates (x y : Wires n m) :
    (productValue x y).gates = 10*(n+1) + 11*width m*width m := by
  simp only [productValue,scoreSum_gates,multiply_gates]

/-- A tie selects the left score, with both residues contributing.
Each comparison wire is computed once, even if used twice. -/
def bestValue (x y : Wires n m) : Output (Wires n m) :=
  let a := wins n x.objective y.objective
  let b := wins n y.objective x.objective
  let top := selectBus (n+1) a.value x.objective y.objective
  let z := combine (width m) a.value b.value x.residue y.residue
  ⟨⟨top.value,z.value⟩,a.gates + b.gates + top.gates + z.gates⟩

theorem bestValue_spec (x y : Wires n m) :
    readValue (bestValue x y).value = best (readValue x) (readValue y) := by
  refine Prod.ext (maximum_score n x.objective y.objective) ?_
  change decode m (combine (width m) (wins n x.objective y.objective).value
    (wins n y.objective x.objective).value x.residue y.residue).value = _
  rw [wins_spec,wins_spec,max_comm (score n y.objective) (score n x.objective)]
  exact combine_spec m x.residue y.residue (score n x.objective) (score n y.objective)

theorem bestValue_gates (x y : Wires n m) :
    (bestValue x y).gates = 15*(n+1) + 7*width m := by
  simp only [bestValue,wins_gates,combine_gates,selectBus]
  omega

/-- Price the actual bind and collection calls, allowing one extra
residue product per emission for the local factor. Branch generation,
input encoding, key processing and final lookup are outside this count. -/
def valueGates {b : ℕ} (n m : ℕ) (t : Tree b) :=
  let k := width m
  let X := (base m : Word m)
  valueCost X (10*(n+1) + 11*k*k) (15*(n+1) + 7*k) t +
    (incoming (compile X t)).length * (11*k*k)

theorem valueGates_bound {b : ℕ} (n m : ℕ) (t : Tree b) :
    let k := width m
    valueGates n m t ≤ 2^attemptBits b * (33*k*k + 7*k + 35*(n+1)) := by
  intro k
  let X := (base m : Word m)
  have cost := value_bound X (10*(n+1) + 11*k*k) (15*(n+1) + 7*k) t
  have rows := Nat.mul_le_mul_right (11*k*k) (incoming_length X t)
  refine (Nat.add_le_add cost rows).trans ?_
  rw [← mul_add,show 2*(10*(n+1) + 11*k*k) + (15*(n+1) + 7*k) + 11*k*k =
    33*k*k + 7*k + 35*(n+1) by ring]
  exact Nat.mul_le_mul_right _ (attempts_power b)

theorem scheduled_value_gates {V : Type} [DecidableEq V] (a : Input V)
    (t : ℕ) (td : NiceTD V) (B : ℕ) :
    let m := td.introEdges.card
    let k := width m
    let n := Nat.log 2 m + 1 + B
    total (valueGates n m) (instructions a t td) ≤
      td.nodeCount * (2^attemptBits (t+1) * (33*k*k + 7*k + 35*(n+1))) := by
  intro m k n
  simpa only [instructions,schedule_nodes] using
    total_bound (valueGates n m) (2^attemptBits (t+1) * (33*k*k + 7*k + 35*(n+1)))
      (valueGates_bound n m) (instructions a t td)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.load_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.productValue_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.productValue_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.bestValue_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.bestValue_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.valueGates_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.scheduled_value_gates
