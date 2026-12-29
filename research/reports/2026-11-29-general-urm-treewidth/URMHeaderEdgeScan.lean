import URMHeaderScan
import URMNodeClock
import URMEdgeTapeCapture
import URMEdgeTapeLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open URMTreewidth Dense Linker Linker.Producer CodeGen.Roster
open Returns (Head)
open Linker.Allocation.Preorder.Endpoints (Pair)
variable {b k : ℕ}

structure EdgeFile where
  source : Head
  gates : ℕ
  nodes : ℕ
  paid : ℕ

/-- Read the actual stop and marks of the capture. Keep the
orientation gates in the catalog bill, and also pay them here. -/
def gather (r : Allocation.Bank b (k+1)) (x : Head) (g : List Bool) :=
  let z := Allocation.Preorder.EdgeTape.capture r x g
  let y := Allocation.Preorder.place (Allocation.Preorder.tapes z.device)
  let n := NodeClock.recover z.tally
  ((y.1,y.2+z.device.traffic),
    EdgeFile.mk (Allocation.Preorder.Motion.fresh z.codes) z.gates n.1 (z.writes+n.2+z.gates))

def edgeFile (N : ℕ) (ps : List (Pair k)) : EdgeFile :=
  let z := Allocation.Preorder.EdgeTape.batch ps
  ⟨Allocation.Preorder.Motion.fresh z.value.reverse,z.gates,N,
    2*z.value.length+2*(N+1)+NodeClock.price N+z.gates⟩

theorem gather_eq (c : NiceTD (Bus (k+1))) (r : Allocation.Bank (b+1) (k+1))
    (xs f g : List Bool) :
    let x : Head := ⟨Allocation.treeBits c ++ xs,f⟩
    gather r x g = (Allocation.Preorder.supply r x g,edgeFile c.nodeCount (endpoints c)) := by
  simp only [gather,Allocation.Preorder.EdgeTape.capture_eq,NodeClock.recover_eq,
    Allocation.Preorder.supply,edgeFile]

variable {V : Type} [LinearOrder V] [Fintype V]

theorem gather_named (t B : ℕ) (td : NiceTD V) (a : Input V)
    (Q D : Finset (Sym2 V)) (f g : List Bool) :
    let x : Head := ⟨Allocation.namedInput B td a Q D,f⟩
    let r := Allocation.blank (t+1) (vertexLog V+1)
    gather r x g = (Allocation.Preorder.supply r x g,edgeFile td.nodeCount (pairs (root t td))) := by
  simp only [Allocation.namedInput,gather_eq,Allocation.named_nodes,
    Allocation.Preorder.Endpoints.root_eq t td]

def edgeScan (t B q m : ℕ) (x : InputTape t) (w : Head) (g : List Bool) :=
  let y := Slots.splitInput x.val
  let h := clocks x
  let k := Nat.log 2 q
  let n := Nat.log 2 m+1+B
  let r := CodeGen.Emit.Feed.clock w
  let s := gather (Allocation.blank (t+1) (k+1)) y.1.source g
  let z := Control.idle (t := t) (k := k) m ⟨[false],2⟩
    ⟨y.1.first.live,h.2.1⟩ ⟨y.1.second.live,h.2.2⟩ [] 0
  let ports := Control.writer (t := t) ⟨y.1.param,h.1⟩ n k m
  ((Control.Fine.finish ports (Control.boot r.made.live s.1.1 z),y.2.2+(s.1.2+r.work)),s.2)

theorem edgeScan_named (t B : ℕ) (td : NiceTD V) (a : Input V)
    (Q D : Finset (Sym2 V)) (f g : List Bool) (w : Head) :
    let x := prefixed t (Allocation.namedInput B td a Q D) f
    let q := Fintype.card V
    let m := td.introEdges.card
    edgeScan t B q m x w g =
      (Header.scan t B q m x w g,edgeFile td.nodeCount (pairs (root t td))) := by
  intro x q m
  have src : (Slots.splitInput x.val).1.source =
      ⟨Allocation.namedInput B td a Q D,(KeyBits.tag t []).reverse ++ f⟩ := by
    simp only [x,prefixed,Slots.split_eq,Slots.ready]
  have d : Nat.log 2 q = vertexLog V := rfl
  simp only [edgeScan,Header.scan,src,d,gather_named]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.gather_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.gather_named
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.edgeScan_named
