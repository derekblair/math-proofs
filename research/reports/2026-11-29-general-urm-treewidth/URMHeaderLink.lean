import URMHeaderInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open URMTreewidth Linker Linker.Producer Dense
open KeyBits (tag)

/-- Consume the actual dirty word, then link the archive with the
dense suffix returned by the controller. Neither a marker source,
a fresh word nor a table is supplied. -/
def linked (t B N q m : ℕ) (tape : Tape t q) (h u g : List Bool) :
    Option ((IndexTape.Ready m × ℕ) × ℕ) :=
  let x := start tape h u
  let y := Front.scan t B N q m x.1 x.2.1 g
  match y.1.pc,y.1.user.current with
  | .done,some a =>
    let n := Nat.log 2 m+1+B
    let ds := readDense (Nat.log 2 q+1) q n y.1.input
    let k := ds.value.value.length - m
    let out := release y.1.user.archive []
    let z := Handoff.link t N k m (pairs a.label) ds.value.value out.out
    let r := z.1
    some ((⟨⟨⟨r.previous.1,k,ds.rest,out.cost⟩,r.previous.2.1,r.previous.2.2⟩,
      r.jobs,r.tables,r.terminal⟩,z.2),y.2+y.1.user.work+y.1.work+x.2.2)
  | _,_ => none

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def increase (t : ℕ) (td : NiceTD V) := Front.extra t td + fee (Fintype.card V)

theorem linked_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f h u g : List Bool) :
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    let m := td.introEdges.card
    let x := prefixed t xs (spent t q xs f h u)
    let y := production t B td.nodeCount q m x
    Header.linked t B td.nodeCount q m (pack t q xs f) h u g =
      some (y.1,y.2+Control.overhead t td+increase t td) := by
  intro xs q m x y
  have ctrl := Control.execute_named valid B a Q D (spent t q xs f h u)
  simp only [Control.execute,Control.dispatch_named valid B a Q D,Control.readyAt,
    Option.some.injEq,Prod.mk.injEq] at ctrl
  have eq := scan_eq t B td.nodeCount q m x (convert (pack t q xs f).val h u).spare g
    (convert_eq q (tag t xs) f h u).2.2.1
  dsimp only [y,x,m,q,xs] at eq ctrl ⊢
  simp only [Header.linked,start_eq,eq,Front.scan_named valid B a Q D,
    Control.dispatch_named valid B a Q D,Control.readyAt,Option.some.injEq,Prod.mk.injEq,increase]
  exact ⟨ctrl.1,by have paid := ctrl.2; omega⟩

theorem increase_le (valid : td.RootValid G t) :
    increase t td ≤ 7*Allocation.overheadCost t td + td.nodeCount +
      10*Allocation.Preorder.files (t+1) (vertexLog V+1) td.nodeCount +
      18*(vertexLog V+1)+4+21*Fintype.card V+16 := by
  have a := Allocation.Preorder.increment_le valid
  have b := fee_le (Fintype.card V)
  unfold increase Front.extra
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.linked_named
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.increase_le
