import URMDenseSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
open Assembly Routing Sequential KeyBits URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] {w : ℕ}

/-- Write N for the square of the vertex count. Layout has a
polynomial bound even before the exponential factor is applied. -/
def allowance (w n m N D b extra : ℕ) :=
  layoutCost w n m N N D + 2*N +
    (Selector.cost w (Selector.addrWidth D b) m (D*3) +
      ((D+1)*(Canon.factor b + gateLimit b) + Sequential.budget n m (D*3) m extra)) *
      2^(attemptBits b + attemptBits b)

theorem combined (p : BitField (Sym2 V) w) (t B : ℕ) (td : NiceTD V)
    (a : Input V) (Q D : Finset (Sym2 V)) (extra : ℕ) :
    let E := td.introEdges
    let m := E.card
    let n := Nat.log 2 m + 1 + B
    let y := encoded p t B td a Q D
    y.gates + (Canon.keyBuild t td + (2*(outside E).card +
      (keyGates t n td + Sequential.budget n m y.value.steps m extra))) ≤
      allowance w n m (Fintype.card V * Fintype.card V) td.nodeCount (t+1) extra := by
  intro E m n y
  let f := numbering E
  have layout := layout_bound w n td
  have control := Selector.generate_bound t B td f w
  have prior := Canon.combined t B td f m extra
  unfold y
  rw [encoded_spec]
  apply (Nat.add_le_add (Nat.add_le_add layout control) prior).trans
  unfold allowance
  exact le_of_eq (by ring)

/-- Count the actual tape length and measured gates and transfers of
one walk. Its initial solve is already included. The two prefix terms
account for the guard read and its OR chain. -/
def measured {α : Type} (t n : ℕ) (td : NiceTD V)
    (y : Output (Streams td.introEdges.card)) (z : Measured α) :=
  y.gates + (Canon.keyBuild t td + (2*(outside td.introEdges).card +
    (keyGates t n td + (y.value.tape.length + z.out.gates + (z.reads+z.writes)))))

theorem measured_bound {α : Type} (p : BitField (Sym2 V) w) (t B : ℕ) (td : NiceTD V)
    (a : Input V) (Q D : Finset (Sym2 V)) (extra : ℕ) (z : Measured α) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let y := encoded p t B td a Q D
    Costs n m y.value.steps m extra z →
    measured t n td y z ≤
      allowance w n m (Fintype.card V * Fintype.card V) td.nodeCount (t+1) extra := by
  intro m n y h
  have len : y.value.tape.length = tapeBits n m y.value.steps := by
    unfold y
    simp only [encoded_spec,expected,program_eq,List.length_ofFn]
  rw [measured,len,measured_eq h]
  exact combined p t B td a Q D extra

theorem index_bounds (p : BitField (Sym2 V) w) (t B : ℕ) (td : NiceTD V)
    (a : Input V) (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let y := encoded p t B td a Q D
    let z := walk n (outside td.introEdges).card y.value k
    let N := Fintype.card V * Fintype.card V
    (∀ i, measured t n td y (z.unrank i) ≤ allowance w n m N td.nodeCount (t+1) 9) ∧
    (∀ M, measured t n td y (z.rank M) ≤ allowance w n m N td.nodeCount (t+1) 6) := by
  intro m n y z N
  obtain ⟨lo,hi⟩ := walk_cost p t B td a Q D k
  exact ⟨fun i => measured_bound p t B td a Q D 9 (z.unrank i) (lo i),
    fun M => measured_bound p t B td a Q D 6 (z.rank M) (hi M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.combined
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.measured_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.index_bounds
