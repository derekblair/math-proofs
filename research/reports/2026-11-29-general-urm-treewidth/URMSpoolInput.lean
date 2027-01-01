import URMSpoolTree
import URMForestSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
open URMTreewidth Dense Linker Linker.Producer Linker.Template Sequential
variable {k n : ℕ}

theorem read_length (t N g m : ℕ) (o : Outline (t+1) k)
    (ds : List (PairData ((k+1)+(k+1)) n))
    (le : Returns.nodes (description n m o) ≤ N) :
    let w := (wordProduce n m o).val.value.value.script []
    (Returns.link t N g m (pairs o) ds w.1).value.reads = w.2 := by
  simp only [wordProduce_eq,write_eq,Returns.link,Returns.observe_eq (description n m o)
    (Frames.description_fits n m o) N le]

/-- Only the new writer's work is metered here. The other prices
will be charged by comparison with the earlier ledger. -/
structure Linked (m : ℕ) where
  program : Output (Streams m)
  guard : ℕ
  rest : List Bool
  work : ℕ

def linkAt (t B N q m k : ℕ) (c : Readout (Outline (t+1) k)) : Linked m :=
  let n := Nat.log 2 m + 1 + B
  let d := readDense (k+1) q n c.rest
  let g := d.value.value.length - m
  let w := generate n m c.value []
  let z := Returns.link t N g m (pairs c.value) d.value.value w.out
  ⟨z.value.value,g,d.rest,w.cost⟩

def Agrees {m : ℕ} (x : Linked m) (p : Readout (Prepared m)) :=
  x.program = p.value.program ∧ x.guard = p.value.guard ∧ x.rest = p.rest ∧
    x.work ≤ 20*p.value.transfers+5

theorem linkAt_spec (t B N q m k : ℕ) (c : Readout (Outline (t+1) k))
    (le : Returns.nodes (description (Nat.log 2 m + 1 + B) m c.value) ≤ N) :
    Agrees (linkAt t B N q m k c) (framedAt t B N q m k c).value := by
  let n := Nat.log 2 m + 1 + B
  let d := readDense (k+1) q n c.rest
  have hi := generate_spec n m c.value []
  have len := read_length t N (d.value.value.length-m) m c.value d.value.value le
  dsimp only [d,n] at len
  dsimp only [n] at hi
  have twice (j : ℕ) : 40*j+5 = 20*(j+j)+5 := by omega
  refine ⟨?_,rfl,rfl,?_⟩
  · simp only [linkAt,framedAt,hi.1]
  · simp only [linkAt,framedAt,len,← twice]
    exact hi.2.2

def readBits (t B N q m : ℕ) (xs : List Bool) :=
  let k := Nat.log 2 q
  let c := readOutline t k N (slotInput t N q xs).1
  linkAt t B N q m k c

theorem readBits_spec (t B N q m : ℕ) (xs : List Bool) (le : enoughNodes t B N q m xs) :
    Agrees (readBits t B N q m xs) (framedRead t B N q m xs).value.result :=
  linkAt_spec t B N q m (Nat.log 2 q) (readOutline t (Nat.log 2 q) N (slotInput t N q xs).1) le

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def fromNamed (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  readBits t B td.nodeCount (Fintype.card V) td.introEdges.card (Allocation.namedInput B td a Q D)

theorem fromNamed_spec (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    Agrees (fromNamed t B td a Q D) (framedPrepare t B td a Q D).value.result :=
  readBits_spec _ _ _ _ _ _ (prepare_nodes valid B a Q D)

theorem unread (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (tail : List Bool) :
    (readBits t B td.nodeCount (Fintype.card V) td.introEdges.card
      (Allocation.namedInput B td a Q D ++ tail)).rest = tail :=
  (readBits_spec _ _ _ _ _ _ (named_nodes valid B a Q D tail)).2.2.1.trans
    (Forest.rest_eq valid B a Q D tail)

theorem work_limit (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    (fromNamed t B td a Q D).work ≤ 40*readLimit t B td+5 := by
  have h := (fromNamed_spec valid B a Q D).2.2.2
  rw [framedPrepare_eq valid,← Forest.prepare_eq t B td a Q D,
    (Stream.prepare_tests valid B a Q D).2.2] at h
  have room := source_length t B td
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.read_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.linkAt_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.readBits_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.fromNamed_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.unread
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.work_limit
