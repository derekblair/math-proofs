import URMOperandLink
import URMForestSavedInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
open URMTreewidth Returns Linker Linker.Producer Dense Sequential
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

structure Ready (m : ℕ) where
  result : Spool.Linked m
  work : ℕ
  cells : List Bool

def prepareAt (t B N q m k : ℕ) (c : Readout (Outline (t+1) k)) : Ready m :=
  let n := Nat.log 2 m + 1 + B
  let d := readDense (k+1) q n c.rest
  let g := d.value.value.length - m
  let w := Spool.generate n m c.value []
  let z := finishTape t N g m (pairs c.value) d.value.value w.out
  ⟨⟨z.1,g,d.rest,w.cost⟩,z.2.1,z.2.2⟩

theorem prepareAt_spec (t B N q m k : ℕ) (c : Readout (Outline (t+1) k))
    (le : nodes (description (Nat.log 2 m + 1 + B) m c.value) ≤ N) :
    let n := Nat.log 2 m + 1 + B
    let w := (k+1)+(k+1)
    let h := Selector.addrWidth N (t+1)
    let s := (wordProduce n m c.value).val.value.value.script []
    let z := prepareAt t B N q m k c
    z.result = Spool.linkAt t B N q m k c ∧
      z.work ≤ 2*(measured (t+1) N s.1 (emptyBuffer w h n m)).2 ∧
      z.cells.length ≤ turns (description n m c.value) * capacity (t+1) w h n m := by
  let d := readDense (k+1) q (Nat.log 2 m + 1 + B) c.rest
  refine ⟨?_,finish_bounds t N (d.value.value.length-m) m c.value d.value.value le []⟩
  have eq := finish_eq t N (d.value.value.length-m) m c.value d.value.value le []
  dsimp only [d] at eq
  simp only [prepareAt,Spool.linkAt,eq]

def readTape (t B N q m : ℕ) (xs : List Bool) : Ready m :=
  let k := Nat.log 2 q
  prepareAt t B N q m k (readOutline t k N (slotInput t N q xs).1)

theorem readTape_spec (t B N q m : ℕ) (xs : List Bool) (le : enoughNodes t B N q m xs) :
    let k := Nat.log 2 q
    let c := readOutline t k N (slotInput t N q xs).1
    let z := readTape t B N q m xs
    let n := Nat.log 2 m + 1 + B
    z.result = Spool.readBits t B N q m xs ∧ z.work ≤ 2*savedAt t B N q m xs ∧
      z.cells.length ≤ turns (description n m c.value) *
        capacity (t+1) ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m :=
  prepareAt_spec t B N q m (Nat.log 2 q) (readOutline t (Nat.log 2 q) N (slotInput t N q xs).1) le

def named (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  readTape t B td.nodeCount (Fintype.card V) td.introEdges.card (Allocation.namedInput B td a Q D)

theorem named_spec (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    let z := named t B td a Q D
    z.result = Spool.fromNamed t B td a Q D ∧ z.work ≤ 2*savedPrepare t B td a Q D := by
  have h := readTape_spec _ _ _ _ _ _ (prepare_nodes valid B a Q D)
  exact ⟨h.1,h.2.1⟩

theorem preserve_tail (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (tail : List Bool) :
    (readTape t B td.nodeCount (Fintype.card V) td.introEdges.card
      (Allocation.namedInput B td a Q D ++ tail)).result.rest = tail := by
  rw [(readTape_spec _ _ _ _ _ _ (named_nodes valid B a Q D tail)).1]
  exact Spool.unread valid B a Q D tail

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.prepareAt_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.readTape_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.named_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.preserve_tail
