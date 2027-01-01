import URMFusedExecute
import URMAttachInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open URMTreewidth Linker Linker.Producer Dense Sequential
variable {k n : ℕ}

def link (t N g m : ℕ) (ps : List (Bus (k+1) × Bus (k+1)))
    (ds : List (PairData ((k+1)+(k+1)) n)) (s : List Bool) : IndexTape.Linked m × ℕ :=
  let h := Selector.addrWidth N (t+1)
  let a := execute (t+1) N s (emptyBuffer ((k+1)+(k+1)) h n m)
  let p := IndexTape.seal t a.1.1.1.value.value.value
  let z := layoutWith g ps ds p.1.value
  (⟨(⟨z.value,(p.1.gates+a.1.1.1.value.value.gates)+z.gates⟩,a.1.1.2),
    a.1.2.1,a.1.2.2,p.2⟩,a.2)

theorem link_eq (t N g m : ℕ) (o : Outline (t+1) k)
    (ds : List (PairData ((k+1)+(k+1)) n)) :
    link t N g m (pairs o) ds (Spool.generate n m o []).out =
      Attach.link t N g m (pairs o) ds (Spool.generate n m o []).out := by
  simp only [link,Attach.link,execute_eq]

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
    readAt t B N q m k c = Attach.readAt t B N q m k c := by
  simp only [readAt,link_eq,Attach.readAt]

def readInput (t B N q m : ℕ) (xs : List Bool) :=
  let k := Nat.log 2 q
  readAt t B N q m k (readOutline t k N (slotInput t N q xs).1)

/-- Unconditional on the outside bits. The inside tape is always
generated, even if the decoded outline exceeds the step budget. -/
theorem read_eq (t B N q m : ℕ) (xs : List Bool) :
    readInput t B N q m xs = Attach.readInput t B N q m xs := by
  simp only [readInput,readAt_eq,Attach.readInput]

variable {V : Type} [LinearOrder V] [Fintype V]

def named (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  readInput t B td.nodeCount (Fintype.card V) td.introEdges.card (Allocation.namedInput B td a Q D)

theorem named_eq (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    named t B td a Q D = Attach.named t B td a Q D :=
  read_eq _ _ _ _ _ _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.link_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.readAt_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.read_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.named_eq
