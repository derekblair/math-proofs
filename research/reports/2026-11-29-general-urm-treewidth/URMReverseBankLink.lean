import URMReverseBankInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
open Dense Linker.Producer Forest.Stream
open Forest.Stream.Returns (Head)
open Endpoints (Pair)

def render {k h n m : ℕ} (z : (Output (Packed ((k+1)+(k+1)) m)) × ℕ)
    (orientation : ℕ) (a : Catalog ((k+1)+(k+1)) h n m) : Output (Streams m) × ℕ :=
  let y := z.1
  let r := serializeBits y.value.tags a
  (⟨⟨a.ops.length,r.value,y.value.input,y.value.force,y.value.permit⟩,
    orientation+(y.gates+r.gates)⟩,z.2)

/-- No dense row list is passed to the linker. Its guard length
uses the size of the generated tag array, a typed dimension. -/
def link (k q t N n m : ℕ) (x : Head) (orientation : ℕ) (data : Head) (s : List Bool) :
    (IndexTape.Linked m × ℕ) × ℕ × ℕ :=
  let ts := pairTags (k+1) q
  let g := ts.value.length - m
  let buf := emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m
  let a := Handoff.sample (t+1) (2*N) (Handoff.boot buf s)
  let r := Handoff.root buf a.1.1.1
  let p := Handoff.seal t r.1
  let z := render (k := k) (build (k+1+k) n m g ts.value data x) orientation p.1.value
  ((⟨(⟨z.1.value,(p.1.gates+r.1.gates)+z.1.gates⟩,r.2),a.1.1.2,a.1.2,p.2⟩,a.2),
    g,z.2+ts.gates)

def extra (k q n m H : ℕ) := setupCost ((k+1)+(k+1)) n m (H-m) H + q*(5*(k+1))

variable {V : Type} [LinearOrder V] [Fintype V]

theorem link_named (t N n m : ℕ) (a : Input V) (Q D : Finset (Sym2 V))
    (ps : List (Pair (vertexLog V))) (s f : List Bool) :
    let k := vertexLog V
    let q := Fintype.card V
    let H := (allPairs V).card
    let es := orientList k ps
    link k q t N n m (Motion.fresh (batch ps).value.reverse) (batch ps).gates
        ⟨denseBits n a Q D,f⟩ s =
      (Handoff.link t N (H-m) m ps (inputRows (edgeCode V) n a Q D) s,
        H-m,H*rowCharge es.value+extra k q n m H) := by
  have len : (pairTags (vertexLog V+1) (Fintype.card V)).value.length = (allPairs V).card := by
    simp only [tags_spec,List.length_map,ordered_length]
  have cost : (pairTags (vertexLog V+1) (Fintype.card V)).gates =
      Fintype.card V*(5*(vertexLog V+1)) := by rw [tags_spec]
  simp only [link,batch,len,build_named,cost,render,Handoff.link,layoutWith,extra]
  <;> simp only [add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.link_named
