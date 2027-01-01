import URMDirectFront

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Front
open URMTreewidth Linker Linker.Producer Dense

/-- Start from the bare named bits with two initial free lists.
Use the generated count and prefix. The data reader receives
the suffix returned by the expanded controller. -/
def linked (t B N q m : ℕ) (xs f g : List Bool) : Option ((IndexTape.Ready m × ℕ) × ℕ) :=
  let x := Source.generate t q xs f
  let y := Front.scan t B N q m x.1 x.2.1 g
  match y.1.pc,y.1.user.current with
  | .done,some u =>
    let n := Nat.log 2 m+1+B
    let ds := readDense (Nat.log 2 q+1) q n y.1.input
    let k := ds.value.value.length - m
    let out := release y.1.user.archive []
    let z := Handoff.link t N k m (pairs u.label) ds.value.value out.out
    let r := z.1
    some ((⟨⟨⟨r.previous.1,k,ds.rest,out.cost⟩,r.previous.2.1,r.previous.2.2⟩,
      r.jobs,r.tables,r.terminal⟩,z.2),y.2+y.1.user.work+y.1.work+x.2.2)
  | _,_ => none

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def increase (t : ℕ) (td : NiceTD V) := Front.extra t td + Source.fee t (Fintype.card V)

theorem linked_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f g : List Bool) :
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    let m := td.introEdges.card
    let x := prefixed t xs (f.drop (t+1))
    let y := production t B td.nodeCount q m x
    Front.linked t B td.nodeCount q m xs f g =
      some (y.1,y.2+Control.overhead t td+increase t td) := by
  have h := Control.execute_named valid B a Q D (f.drop (t+1))
  simp only [Control.execute,Control.dispatch_named valid B a Q D,Control.readyAt,
    Option.some.injEq,Prod.mk.injEq] at h
  simp only [Front.linked,Source.generate_eq,scan_named valid B a Q D,
    Control.dispatch_named valid B a Q D,Control.readyAt,Option.some.injEq,Prod.mk.injEq,increase]
  exact ⟨h.1,by have fee := h.2; omega⟩

theorem increase_le (valid : td.RootValid G t) :
    increase t td ≤ 7*Allocation.overheadCost t td + td.nodeCount +
      10*Allocation.Preorder.files (t+1) (vertexLog V+1) td.nodeCount +
      18*(vertexLog V+1)+4+64*(t+Fintype.card V+1) := by
  have a := Allocation.Preorder.increment_le valid
  have b := Source.fee_le t (Fintype.card V)
  unfold increase Front.extra
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Front
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Front.linked_named
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Front.increase_le
