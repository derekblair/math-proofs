import URMStreamFrameNode

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
open Linker Linker.Template Linker.Producer Dense Sequential
open TableTape.Tags (scriptCharge)
variable {k n : ℕ}

def link (t N g m : ℕ) (ps : List (Bus (k+1) × Bus (k+1)))
    (ds : List (PairData ((k+1)+(k+1)) n)) (s : List Bool) :
    Tally (Readout (Output (Streams m))) :=
  let h := Selector.addrWidth N (t+1)
  let a := readNode (t+1) N s (emptyBuffer ((k+1)+(k+1)) h n m)
  let p := sealCatalog t a.value.value.value
  let z := layoutWith g ps ds p.value
  ⟨⟨⟨z.value,(p.gates+a.value.value.gates)+z.gates⟩,a.value.rest,a.value.reads⟩,
    a.gates,a.traffic,a.control⟩

theorem link_tape (t N g m : ℕ) (ps : List (Bus (k+1) × Bus (k+1)))
    (ds : List (PairData ((k+1)+(k+1)) n))
    (data : Script (t+1) ((k+1)+(k+1)) n m) (ok : Fits data)
    (le : Template.depth data ≤ N) (tail : List Bool) :
    let a := Stream.link t N g m ps ds (tape data ++ tail)
    link t N g m ps ds (tape data ++ tail) =
      ⟨a.out,scriptCharge gates data,4*headers data,
        a.tests+scriptCharge carries data+headers data⟩ := by
  simp only [link,Stream.link,readNode_eq data ok N le,linkNode_prefix data N le,
    linkNode_tests data N le]

/-- One write and one read already occur in the transfer bound.
The two transfers bound the decisions since pop tests and carries
share one length. Double the transfer allowance to include scratch
accesses and the corresponding head moves. -/
theorem link_script (t N g m : ℕ) (o : Outline (t+1) k)
    (ds : List (PairData ((k+1)+(k+1)) n))
    (le : Template.depth (description n m o) ≤ N) (tail : List Bool) :
    let w := (Stream.produce n m o).value.script tail
    let a := Stream.link t N g m (pairs o) ds w.1
    let z := link t N g m (pairs o) ds w.1
    z = ⟨a.out,total (TableTape.Raw.nodeCost m) (openTree o),
      4*headers (description n m o),
      a.tests+total (TableTape.Raw.nodeTests m) (openTree o)+headers (description n m o)⟩ ∧
    z.traffic ≤ 2*(w.2+z.value.reads) ∧ z.control ≤ w.2+z.value.reads := by
  let data := description n m o
  have h := (Stream.link t N g m (pairs o) ds (tape data ++ tail)).small
  have c := headers_carries data
  have reads : (Stream.link t N g m (pairs o) ds (tape data ++ tail)).out.reads =
      (tape data).length := by
    simp only [Stream.link,linkNode_prefix data N le]
  simp only [Stream.write_eq]
  rw [link_tape t N g m (pairs o) ds (description n m o) (description_fits n m o) le tail]
  constructor
  · simp only [description_gates,description_carries]
  · have allowance {f r l u v : ℕ} (hf : f ≤ r) (hc : u+v ≤ l) (hr : r = l) :
        4*v ≤ 2*(l+r) ∧ f+u+v ≤ l+r := by constructor <;> omega
    exact allowance h c reads

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.link_tape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.link_script
