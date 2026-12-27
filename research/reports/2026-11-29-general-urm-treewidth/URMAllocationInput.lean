import URMAllocationReader

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
open URMTreewidth Dense Sequential Producer

/-- Only the tree prefix is replaced. The previous reader charges
for the new prefix and for the unchanged dense records. -/
structure Run (m : ℕ) where
  result : Readout (Prepared m)
  overhead : ℕ

def runAt (t B N q m d : ℕ) (xs : List Bool) : Run m :=
  let c := readTree d N xs
  let y := translate c.value (blank (t+1) d)
  let z := emit c.rest y.bits
  ⟨readProgram t B N q m z.1,c.reads+y.gates+y.probes+z.2⟩

def run (t B N q m : ℕ) (xs : List Bool) : Run m :=
  runAt t B N q m (Nat.log 2 q + 1) xs

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def namedInput (B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  let n := Nat.log 2 td.introEdges.card + 1 + B
  treeBits (named td) ++ denseBits n a Q D

def prepare (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  run t B td.nodeCount (Fintype.card V) td.introEdges.card (namedInput B td a Q D)

def overheadCost (t : ℕ) (td : NiceTD V) :=
  let c := named td
  let y := translate c (blank (t+1) (vertexLog V+1))
  (treeBits c).length + gateCount (t+1) c + y.probes + (outlineBits (root t td)).length

theorem read_named (td : NiceTD V) (tail : List Bool) :
    readTree (vertexLog V+1) td.nodeCount (treeBits (named td) ++ tail) =
      ⟨named td,tail,(treeBits (named td)).length⟩ :=
  read_tree _ _ (named_nodes td).le tail

theorem run_eq (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (tail : List Bool) :
    let m := td.introEdges.card
    run t B td.nodeCount (Fintype.card V) m (namedInput B td a Q D ++ tail) =
      ⟨readProgram t B td.nodeCount (Fintype.card V) m (input t B td a Q D ++ tail),
       overheadCost t td⟩ := by
  change runAt t B td.nodeCount (Fintype.card V) td.introEdges.card (vertexLog V+1)
    (namedInput B td a Q D ++ tail) = _
  simp only [runAt,namedInput,List.append_assoc,read_named,emit_spec,translate_root valid,
    translate_gates,input,overheadCost] <;> rfl

theorem rest_eq (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (tail : List Bool) :
    (run t B td.nodeCount (Fintype.card V) td.introEdges.card
      (namedInput B td a Q D ++ tail)).result.rest = tail := by
  rw [run_eq valid]
  simp only [Producer.run_spec]

theorem prepare_eq (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    prepare t B td a Q D = ⟨prepareInput t B td a Q D,overheadCost t td⟩ := by
  have eq := run_eq valid B a Q D []
  simp only [List.append_nil] at eq
  exact eq

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.read_named
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.run_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.rest_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.prepare_eq
