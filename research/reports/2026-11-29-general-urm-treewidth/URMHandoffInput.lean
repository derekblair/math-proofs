import URMHandoffLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open URMTreewidth Linker Linker.Producer Dense Sequential
variable {k n : ℕ}

def readAt (t B N q m k : ℕ) (c : Readout (Outline (t+1) k)) : IndexTape.Ready m × ℕ :=
  let n := Nat.log 2 m + 1 + B
  let d := readDense (k+1) q n c.rest
  let g := d.value.value.length - m
  let w := Spool.generate n m c.value []
  let z := link t N g m (pairs c.value) d.value.value w.out
  let r := z.1
  (⟨⟨⟨r.previous.1,g,d.rest,w.cost⟩,r.previous.2.1,r.previous.2.2⟩,
    r.jobs,r.tables,r.terminal⟩,z.2)

theorem readAt_eq (t B N q m k : ℕ) (c : Readout (Outline (t+1) k)) :
    readAt t B N q m k c = Fused.readAt t B N q m k c := by
  simp only [readAt,link_eq,Fused.readAt]

def readInput (t B N q m : ℕ) (xs : List Bool) :=
  let k := Nat.log 2 q
  readAt t B N q m k (readOutline t k N (slotInput t N q xs).1)

/-- Every bit string has the same guard, program, suffix and counters
as the description reader with lists between successive nodes. -/
theorem read_eq (t B N q m : ℕ) (xs : List Bool) :
    readInput t B N q m xs = Fused.readInput t B N q m xs := by
  simp only [readInput,readAt_eq,Fused.readInput]

variable {V : Type} [LinearOrder V] [Fintype V]

def named (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  readInput t B td.nodeCount (Fintype.card V) td.introEdges.card (Allocation.namedInput B td a Q D)

theorem named_eq (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    named t B td a Q D = Fused.named t B td a Q D :=
  read_eq _ _ _ _ _ _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.readAt_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.read_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.named_eq
