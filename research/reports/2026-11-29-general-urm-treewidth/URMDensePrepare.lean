import URMDenseIntroductions

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
open Assembly Sequential KeyBits URMTreewidth

/-- The two input words for an introduction may come in either order.
Dense pair records use fixed positions, independently of the tree. -/
def prepareBits {k n h m : ℕ} (g : ℕ) (pairs : List (Bus (k+1) × Bus (k+1)))
    (xs : List (PairData ((k+1)+(k+1)) n))
    (ops : Selector.Image ((k+1)+(k+1)) h n m) : Output (Streams m) :=
  let es := orientList k pairs
  let z := wire g es.value xs ops
  ⟨z.value,es.gates+z.gates⟩

variable {V : Type} [LinearOrder V] [Fintype V]

def edgeCode (V : Type) [LinearOrder V] [Fintype V] := Selector.edgeField (vertexCode V)

def fromTree (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  let p := edgeCode V
  let n := Nat.log 2 td.introEdges.card + 1 + B
  let h := Selector.addrWidth td.nodeCount (t+1)
  prepareBits (outside td.introEdges).card ((endpoints td).map twoWords)
    (inputRows p n a Q D) (Selector.image h p (prepare t n td).machine)

theorem fromTree_spec (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    let z := encoded (edgeCode V) t B td a Q D
    fromTree t B td a Q D =
      ⟨z.value,(occurrences td).length*(12*(vertexLog V+1)) + z.gates⟩ := by
  intro z
  simp only [fromTree,prepareBits,orientList_spec]
  <;> rfl

theorem streams_eq (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    (fromTree t B td a Q D).value = expected t B td a Q D := by
  simp only [fromTree_spec,encoded_spec]

def fullAllowance (t B : ℕ) (td : NiceTD V) (extra : ℕ) :=
  let v := vertexLog V+1
  let m := td.introEdges.card
  let n := Nat.log 2 m + 1 + B
  td.nodeCount*(12*v) + allowance (v+v) n m (Fintype.card V * Fintype.card V)
    td.nodeCount (t+1) extra

theorem with_orientation {α : Type} (t B : ℕ) (td : NiceTD V) (a : Input V)
    (Q D : Finset (Sym2 V)) (extra : ℕ) (z : Measured α) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let y := fromTree t B td a Q D
    Costs n m y.value.steps m extra z →
    measured t n td y z ≤ fullAllowance t B td extra := by
  intro m n y
  unfold y
  rw [fromTree_spec]
  intro h
  have base := measured_bound (edgeCode V) t B td a Q D extra z h
  have pairs := Nat.mul_le_mul_right (12*(vertexLog V+1)) (occurrences_length td)
  simp only [measured]
  rw [Nat.add_assoc]
  exact Nat.add_le_add pairs base

/-- The complete measured sum for either index direction, including
the normalization of every occurrence before building the edge bank.
This still assumes the binary instruction operands are supplied. -/
theorem prepared_bounds (t B : ℕ) (td : NiceTD V) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) :
    let n := Nat.log 2 td.introEdges.card + 1 + B
    let y := fromTree t B td a Q D
    let z := walk n (outside td.introEdges).card y.value k
    (∀ i, measured t n td y (z.unrank i) ≤ fullAllowance t B td 9) ∧
    (∀ M, measured t n td y (z.rank M) ≤ fullAllowance t B td 6) := by
  intro n y z
  have prices :
      (∀ i, Costs n td.introEdges.card y.value.steps td.introEdges.card 9 (z.unrank i)) ∧
      (∀ M, Costs n td.introEdges.card y.value.steps td.introEdges.card 6 (z.rank M)) := by
    unfold z y
    rw [fromTree_spec]
    exact walk_cost (edgeCode V) t B td a Q D k
  exact ⟨fun i => with_orientation t B td a Q D 9 (z.unrank i) (prices.1 i),
    fun M => with_orientation t B td a Q D 6 (z.rank M) (prices.2 M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.fromTree_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.streams_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.with_orientation
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.prepared_bounds
