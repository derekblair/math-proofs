import URMEdgeTapeSpace
import URMHandoffLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape
open Dense Sequential Forest.Stream
open Forest.Stream.Returns (Head)
open Endpoints (Pair)
variable {k n h m : ℕ}

/-- One price includes tests, both passes, decoding, and all
comparison gates, independently of any earlier gate budget. -/
def rowCharge {w : ℕ} (es : List (Bus w)) := perRow es + es.length*(2*w+2)

theorem rowCharge_eq {w : ℕ} (es : List (Bus w)) :
    rowCharge es = 12*(words es).length+3*es.length+2 := by
  rw [rowCharge,perRow,words_length]
  ring

def layout (k g : ℕ) (x : Head) (orientation : ℕ)
    (ds : List (PairData ((k+1)+(k+1)) n)) (a : Catalog ((k+1)+(k+1)) h n m) :
    Output (Streams m) × ℕ :=
  let r := mark (w := k+1+k) PairData.tag ds x (Motion.fresh [])
  let y := partitionRows m g r.1.value
  let z := serializeBits y.value.tags a
  (⟨⟨a.ops.length,z.value,y.value.input,y.value.force,y.value.permit⟩,
    orientation+((r.1.gates+y.gates)+z.gates)⟩,r.2+r.1.gates)

theorem layout_eq (g : ℕ) (ps : List (Pair k))
    (ds : List (PairData ((k+1)+(k+1)) n)) (a : Catalog ((k+1)+(k+1)) h n m) :
    layout k g (Motion.fresh (batch ps).value.reverse) (batch ps).gates ds a =
      (Linker.layoutWith g ps ds a,ds.length*rowCharge (orientList k ps).value) := by
  have run := mark_eq (w := k+1+k) PairData.tag ds (orientList k ps).value [] (Nat.zero_le _)
  simp only [layout,batch,Motion.fresh] at run ⊢
  rw [run]
  simp only [Linker.layoutWith,arrange,rowCharge,Nat.mul_add ds.length,
    markRows_gates]

/-- Use the marked rows at the old partition and serialization
ports. The archive is linked once. Both price components are
returned alongside the unchanged result. -/
def link (k t N g m : ℕ) (x : Head) (orientation : ℕ)
    (ds : List (PairData ((k+1)+(k+1)) n)) (s : List Bool) :
    (IndexTape.Linked m × ℕ) × ℕ :=
  let buf := emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m
  let a := Handoff.sample (t+1) (2*N) (Handoff.boot buf s)
  let r := Handoff.root buf a.1.1.1
  let p := Handoff.seal t r.1
  let z := layout k g x orientation ds p.1.value
  ((⟨(⟨z.1.value,(p.1.gates+r.1.gates)+z.1.gates⟩,r.2),a.1.1.2,a.1.2,p.2⟩,a.2),z.2)

theorem link_eq (t N g m : ℕ) (ps : List (Pair k))
    (ds : List (PairData ((k+1)+(k+1)) n)) (s : List Bool) :
    link k t N g m (Motion.fresh (batch ps).value.reverse) (batch ps).gates ds s =
      (Handoff.link t N g m ps ds s,ds.length*rowCharge (orientList k ps).value) := by
  simp only [link,layout_eq,Handoff.link]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.rowCharge_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.layout_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.link_eq
