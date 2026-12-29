import URMHeaderPairs
import URMHeaderBound

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open URMTreewidth Dense Linker Linker.Producer Linker.Allocation
open Returns (Head)
open Sequential.Serial.Ribbon

/-- Retain the fifth tape through the outline stop and its own
last read. Its peak then adds exactly the endpoint bit count,
even when the file is empty. Registers are additional. -/
theorem paired_peak {V : Type} [LinearOrder V] [Fintype V] (t B : ℕ)
    (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) (f h u g : List Bool) :
    let q := Fintype.card V
    let d := vertexLog V+1
    let c := Allocation.named td
    let tail := denseBits (Nat.log 2 td.introEdges.card+1+B) a Q D
    let xs := namedInput B td a Q D
    let y := (translate c (Allocation.blank (t+1) d)).bits.length
    let P := Preorder.width (t+1) d
    let z := Header.record t B q td.introEdges.card xs f h u g
    let e := (Preorder.Endpoints.stream z.1).length
    let cap := y+tail.length+max ((treeBits c).length+(t+1+(q+1+f.length))) y+
      max g.length (Preorder.pending c * P)+P+other t q h u+e
    let obs := files t td.nodeCount q xs f h u g
    (∀ (i j : ℕ) (x : Head) (p : ℕ), Preorder.Motion.Path x p z.2.1 →
      obs i j + Spindle.cells x ≤ cap) ∧
      obs td.nodeCount (2*y+1) + Spindle.cells z.2.1 = cap := by
  intro q d c tail xs y P z e cap obs
  have route : Preorder.Endpoints.Route e z.2.1 z.2.2 := by
    dsimp only [e,z,q,xs]
    rw [record_named]
    exact Preorder.Endpoints.route_eq _
  have len := route.2.1
  obtain ⟨_,_,le,eq⟩ := setup_peak t q c tail f h u g
  have nodes : c.nodeCount = td.nodeCount := Allocation.named_nodes td
  rw [nodes] at le eq
  constructor
  · intro i j x p path
    exact Nat.add_le_add (le i j) (path.grows.trans len.le)
  · exact congrArg₂ Nat.add eq len

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.paired_peak
