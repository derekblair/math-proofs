import URMLinkSize

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template
open URMTreewidth Dense Sequential

/-- The tree is needed only to specify the reference input. This
reader takes dimensions, endpoint words, dense rows and one bit list. -/
def consume {k n : ℕ} (t D g m : ℕ) (pairs : List (Bus (k+1) × Bus (k+1)))
    (rows : List (PairData ((k+1)+(k+1)) n)) (xs : List Bool) :
    Readout (Output (Streams m)) :=
  let data := parse (t+1) ((k+1)+(k+1)) n m D xs
  ⟨linkBits t (Selector.addrWidth D (t+1)) g pairs rows data.value,data.rest,data.reads⟩

variable {V : Type} [LinearOrder V] [Fintype V]

def source (t B : ℕ) (td : NiceTD V) :=
  let m := td.introEdges.card
  script (edgeCode V) (Nat.log 2 m + 1 + B) m td (fun _ => (0 : Fin (t+1)))

def replay (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  let n := Nat.log 2 td.introEdges.card + 1 + B
  consume t td.nodeCount (outside td.introEdges).card td.introEdges.card
    ((endpoints td).map twoWords) (inputRows (edgeCode V) n a Q D) (tape (source t B td))

theorem replay_spec (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    replay t B td a Q D = ⟨linked t B td a Q D,[],(tape (source t B td)).length⟩ := by
  have le : depth (source t B td) ≤ td.nodeCount :=
    depth_bound (edgeCode V) (Nat.log 2 td.introEdges.card + 1 + B)
      td.introEdges.card td (fun _ => (0 : Fin (t+1)))
  have eq := parse_spec (source t B td) td.nodeCount le []
  rw [List.append_nil] at eq
  simp only [replay,consume,eq] <;> rfl

theorem replay_value (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    (replay t B td a Q D).value.value = Dense.expected t B td a Q D := by
  simp only [replay_spec,linked_value]

def readLimit (t B : ℕ) (td : NiceTD V) :=
  let v := vertexLog V+1
  let m := td.introEdges.card
  td.nodeCount * nodeLimit (t+1) (seedWidth (v+v) (Nat.log 2 m + 1 + B) m)

theorem source_length (t B : ℕ) (td : NiceTD V) :
    (tape (source t B td)).length ≤ readLimit t B td :=
  tape_bound (edgeCode V) (Nat.log 2 td.introEdges.card + 1 + B)
    td.introEdges.card td (fun _ => (0 : Fin (t+1)))

/-- Read the branch description once and reuse the compiled program
throughout one direction of the walk. This excludes the writer of
the branch description and the cost of control and wire access. -/
theorem replay_bounds (t B : ℕ) (td : NiceTD V) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) :
    let g := (outside td.introEdges).card
    let n := Nat.log 2 td.introEdges.card + 1 + B
    let y := replay t B td a Q D
    let z := walk n g y.value.value k
    (∀ i, y.reads + bill g y.value (z.unrank i) ≤
      readLimit t B td + (extraLimit t td + fullAllowance t B td 9)) ∧
    (∀ M, y.reads + bill g y.value (z.rank M) ≤
      readLimit t B td + (extraLimit t td + fullAllowance t B td 6)) := by
  simp only [replay_spec]
  obtain ⟨lo,hi⟩ := linked_bounds t B td a Q D k
  exact ⟨fun i => Nat.add_le_add (source_length t B td) (lo i),
    fun M => Nat.add_le_add (source_length t B td) (hi M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.replay_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.replay_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.source_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.replay_bounds
