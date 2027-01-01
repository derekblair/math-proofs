import URMHeaderScan
import URMEndpointPath

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open URMTreewidth Dense Linker Linker.Producer CodeGen.Roster
open Returns (Head)

/-- The allocator delivers the outline and the additional
endpoint readout. Retain the spent head as well as the price. -/
def pairedScan (t B q m : ℕ) (x : InputTape t) (w : Head) (g : List Bool) :=
  let y := Slots.splitInput x.val
  let h := clocks x
  let k := Nat.log 2 q
  let n := Nat.log 2 m+1+B
  let r := CodeGen.Emit.Feed.clock w
  let s := Allocation.Preorder.Endpoints.supplyPairs
    (Allocation.blank (t+1) (k+1)) y.1.source g
  let z := Control.idle (t := t) (k := k) m ⟨[false],2⟩
    ⟨y.1.first.live,h.2.1⟩ ⟨y.1.second.live,h.2.2⟩ [] 0
  let ports := Control.writer (t := t) ⟨y.1.param,h.1⟩ n k m
  ((Control.Fine.finish ports (Control.boot r.made.live s.1.1 z),y.2.2+(s.1.2+r.work)),s.2)

variable {V : Type} [LinearOrder V] [Fintype V]

theorem pairedScan_named (t B : ℕ) (td : NiceTD V) (a : Input V)
    (Q D : Finset (Sym2 V)) (f g : List Bool) (w : Head) :
    let x := prefixed t (Allocation.namedInput B td a Q D) f
    let q := Fintype.card V
    let m := td.introEdges.card
    let ps := pairs (root t td)
    pairedScan t B q m x w g =
      (Header.scan t B q m x w g,ps,⟨[],Allocation.Preorder.Endpoints.stream ps⟩,
        Allocation.Preorder.Endpoints.price ps) := by
  intro x q m ps
  have src : (Slots.splitInput x.val).1.source =
      ⟨Allocation.namedInput B td a Q D,(KeyBits.tag t []).reverse ++ f⟩ := by
    simp only [x,prefixed,Slots.split_eq,Slots.ready]
  have d : Nat.log 2 q = vertexLog V := rfl
  simp only [pairedScan,Header.scan,src,d,Allocation.Preorder.Endpoints.supplyPairs_named,ps]

/-- Observe this very scan, including the entire stale side. -/
def record (t B q m : ℕ) (xs f h u g : List Bool) :=
  let x := start (pack t q xs f) h u
  (pairedScan t B q m x.1 x.2.1 g).2

theorem record_named (t B : ℕ) (td : NiceTD V) (a : Input V)
    (Q D : Finset (Sym2 V)) (f h u g : List Bool) :
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    let ps := pairs (root t td)
    record t B q td.introEdges.card xs f h u g =
      (ps,⟨[],Allocation.Preorder.Endpoints.stream ps⟩,Allocation.Preorder.Endpoints.price ps) := by
  simp only [record,start_eq,pairedScan_named]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.pairedScan_named
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.record_named
