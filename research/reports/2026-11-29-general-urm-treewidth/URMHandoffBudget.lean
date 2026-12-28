import URMHandoffTree
import URMHandoffInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open URMTreewidth Returns Linker Linker.Producer Dense Sequential
variable {k n : ℕ}

theorem link_bound (t N g m : ℕ) (o : Outline (t+1) k)
    (ds : List (PairData ((k+1)+(k+1)) n)) (le : nodes (description n m o) ≤ N) :
    let z := link t N g m (pairs o) ds (Spool.generate n m o []).out
    let buf := emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m
    extra (description n m o) buf ≤ 8*z.1.jobs + z.2 := by
  let buf := emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m
  have spec := Fused.released o N le buf []
  have sub := balance (description n m o) buf (Attach.generated n m o buf).1
  dsimp only [buf] at spec sub
  simp only [link_eq,Fused.link,spec.2.1,spec.2.2]
  exact (Nat.le_add_right _ _).trans sub

/-- A structural charge, evaluated only in the proof. All counts
are determined before either indexing walk. -/
def inputCost (t B N q m : ℕ) (xs : List Bool) :=
  let k := Nat.log 2 q
  let n := Nat.log 2 m + 1 + B
  let o := (readOutline t k N (slotInput t N q xs).1).value
  extra (description n m o) (emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m)

theorem input_le (t B N q m : ℕ) (xs : List Bool) (le : enoughNodes t B N q m xs) :
    let z := readInput t B N q m xs
    inputCost t B N q m xs ≤ 8*z.1.jobs + z.2 := by
  let k := Nat.log 2 q
  let n := Nat.log 2 m + 1 + B
  let c := readOutline t k N (slotInput t N q xs).1
  let ds := (readDense (k+1) q n c.rest).value.value
  exact link_bound t N (ds.length-m) m c.value ds le

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def surcharge (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  inputCost t B td.nodeCount (Fintype.card V) td.introEdges.card (Allocation.namedInput B td a Q D)

theorem surcharge_le (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    let z := named t B td a Q D
    surcharge t B td a Q D ≤ 8*z.1.jobs + z.2 :=
  input_le _ _ _ _ _ _ (prepare_nodes valid B a Q D)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.link_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.input_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.surcharge_le
