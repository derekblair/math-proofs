import URMIndexLink
import URMJobInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open URMTreewidth Linker Linker.Producer KeyBits Dense Sequential

structure Ready (m : ℕ) where
  previous : OperandTape.Ready m
  jobs : ℕ
  tables : ℕ
  terminal : ℕ

def readAt (t B N q m k : ℕ) (c : Readout (Outline (t+1) k)) : Ready m :=
  let n := Nat.log 2 m + 1 + B
  let d := readDense (k+1) q n c.rest
  let g := d.value.value.length - m
  let w := Spool.generate n m c.value []
  let z := finish t N g m (pairs c.value) d.value.value w.out
  ⟨⟨⟨z.previous.1,g,d.rest,w.cost⟩,z.previous.2.1,z.previous.2.2⟩,z.jobs,z.tables,z.terminal⟩

theorem readAt_previous (t B N q m k : ℕ) (c : Readout (Outline (t+1) k)) :
    (readAt t B N q m k c).previous = OperandTape.prepareAt t B N q m k c := by
  simp only [readAt,finish_previous,OperandTape.prepareAt]

theorem readAt_bounds (t B N q m k : ℕ) (c : Readout (Outline (t+1) k))
    (le : Returns.nodes (description (Nat.log 2 m + 1 + B) m c.value) ≤ N) :
    let z := readAt t B N q m k c
    z.tables ≤ 15*z.jobs^2 ∧ z.terminal ≤ 11*keyWidth (t+1)+4+7*z.jobs := by
  let n := Nat.log 2 m + 1 + B
  let ds := (readDense (k+1) q n c.rest).value.value
  let g := ds.length - m
  exact ⟨finish_tables t N g m (pairs c.value) ds (Spool.generate n m c.value []).out,
    finish_terminal t N g m c.value ds le⟩

def readInput (t B N q m : ℕ) (xs : List Bool) :=
  let k := Nat.log 2 q
  readAt t B N q m k (readOutline t k N (slotInput t N q xs).1)

theorem read_previous (t B N q m : ℕ) (xs : List Bool) :
    (readInput t B N q m xs).previous = OperandTape.readTape t B N q m xs := by
  simp only [readInput,readAt_previous,OperandTape.readTape]

theorem read_jobs (t B N q m : ℕ) (xs : List Bool) :
    (readInput t B N q m xs).jobs = JobTape.charged t B N q m xs := by
  simp only [readInput,readAt,finish_jobs,JobTape.charged]

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def named (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  readInput t B td.nodeCount (Fintype.card V) td.introEdges.card (Allocation.namedInput B td a Q D)

theorem named_previous (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    (named t B td a Q D).previous = OperandTape.named t B td a Q D :=
  read_previous _ _ _ _ _ _

theorem named_jobs (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    (named t B td a Q D).jobs = JobTape.jobs t B td a Q D :=
  read_jobs _ _ _ _ _ _

theorem named_bounds (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    let z := named t B td a Q D
    z.tables ≤ 15*z.jobs^2 ∧ z.terminal ≤ 11*keyWidth (t+1)+4+7*z.jobs := by
  let q := Fintype.card V
  let k := Nat.log 2 q
  let N := td.nodeCount
  let xs := Allocation.namedInput B td a Q D
  exact readAt_bounds t B N q td.introEdges.card k (readOutline t k N (slotInput t N q xs).1)
    (prepare_nodes valid B a Q D)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.readAt_previous
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.readAt_bounds
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.read_previous
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.read_jobs
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.named_previous
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.named_jobs
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.named_bounds
