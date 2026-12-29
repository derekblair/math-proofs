import URMDirectSetup
import URMDirectFineResult

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup
open URMTreewidth Linker Linker.Producer Dense CodeGen.Roster
open Returns (Head)

/-- Both inputs of boot come from tape passes. The controller
takes the expanded steps and still uses grouped writer callbacks. -/
def scan (t B N q m : ℕ) (x : InputTape t) (w : Head) :=
  let y := Slots.splitInput x.val
  let h := clocks x
  let k := Nat.log 2 q
  let n := Nat.log 2 m+1+B
  let s := Setup.prepare t N q y.1.source.live w
  let z := Control.idle (t := t) (k := k) m ⟨[false],2⟩
    ⟨y.1.first.live,h.2.1⟩ ⟨y.1.second.live,h.2.2⟩ [] 0
  let ports := Control.writer (t := t) ⟨y.1.param,h.1⟩ n k m
  (Control.Fine.finishRun ports (Control.boot s.clock s.input z),y.2.2+s.work)

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem scan_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f : List Bool) :
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    let m := td.introEdges.card
    let x := prefixed t xs f
    let r := Control.dispatch t B td.nodeCount q m x (2*td.nodeCount)
    Setup.scan t B td.nodeCount q m x (Setup.word q) =
      (r.1,r.2+Setup.extra t td.nodeCount q xs) := by
  intro xs q m x r
  let y := Slots.splitInput x.val
  let h := clocks x
  have par : (⟨y.1.param,h.1⟩ : Param (t+1)) = parameter t := by
    apply Subtype.ext
    simp only [y,x,prefixed,Slots.split_eq,Slots.ready,parameter]
  have src : y.1.source.live = xs := by simp only [y,x,prefixed,Slots.split_eq,Slots.ready]
  unfold y at par src
  unfold h at par
  apply Prod.ext
  · simp only [Setup.scan,Setup.prepare_eq,par]
    exact Control.Fine.agrees_named valid B a Q D f
  · simp only [Setup.scan,Setup.prepare_eq,r,Control.dispatch,src,add_assoc]

/-- Link the actual suffix and the actual archive after the
expanded return. Charge the preparation and control work once. -/
def linked (t B N q m : ℕ) (x : InputTape t) (w : Head) :
    Option ((IndexTape.Ready m × ℕ) × ℕ) :=
  let y := Setup.scan t B N q m x w
  match y.1.pc,y.1.user.current with
  | .done,some u =>
    let n := Nat.log 2 m+1+B
    let ds := readDense (Nat.log 2 q+1) q n y.1.input
    let g := ds.value.value.length - m
    let out := release y.1.user.archive []
    let z := Handoff.link t N g m (pairs u.label) ds.value.value out.out
    let r := z.1
    some ((⟨⟨⟨r.previous.1,g,ds.rest,out.cost⟩,r.previous.2.1,r.previous.2.2⟩,
      r.jobs,r.tables,r.terminal⟩,z.2),y.2+y.1.user.work+y.1.work)
  | _,_ => none

theorem linked_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f : List Bool) :
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    let m := td.introEdges.card
    let x := prefixed t xs f
    let y := production t B td.nodeCount q m x
    Setup.linked t B td.nodeCount q m x (Setup.word q) =
      some (y.1,y.2+Control.overhead t td+Setup.extra t td.nodeCount q xs) := by
  have h := Control.execute_named valid B a Q D f
  simp only [Control.execute,Control.dispatch_named valid B a Q D f,Control.readyAt,
    Option.some.injEq,Prod.mk.injEq] at h
  simp only [Setup.linked,scan_named valid B a Q D f,Control.dispatch_named valid B a Q D f,
    Control.readyAt,Option.some.injEq,Prod.mk.injEq]
  exact ⟨h.1,by have fee := h.2; omega⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup.scan_named
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup.linked_named
