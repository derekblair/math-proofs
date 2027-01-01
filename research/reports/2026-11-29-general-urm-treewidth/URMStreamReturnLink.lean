import URMStreamReturnStop
import URMStreamFrameLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns
open Linker Linker.Template Linker.Producer Dense Sequential
open TableTape.Tags (scriptCharge)
variable {k n : ℕ}

def link (t N g m : ℕ) (ps : List (Bus (k+1) × Bus (k+1)))
    (ds : List (PairData ((k+1)+(k+1)) n)) (s : List Bool) :
    Tally (Readout (Output (Streams m))) :=
  let h := Selector.addrWidth N (t+1)
  let a := observe (t+1) N s (emptyBuffer ((k+1)+(k+1)) h n m)
  let p := sealCatalog t a.value.value.value
  let z := layoutWith g ps ds p.value
  ⟨⟨⟨z.value,(p.gates+a.value.value.gates)+z.gates⟩,a.value.rest,a.value.reads⟩,
    a.gates,a.traffic,a.control⟩

theorem link_tape (t N g m : ℕ) (ps : List (Bus (k+1) × Bus (k+1)))
    (ds : List (PairData ((k+1)+(k+1)) n))
    (data : Script (t+1) ((k+1)+(k+1)) n m) (ok : Frames.Fits data)
    (le : nodes data ≤ N) (tail : List Bool) :
    let a := Stream.link t N g m ps ds (tape data ++ tail)
    link t N g m ps ds (tape data ++ tail) =
      ⟨a.out,scriptCharge Frames.gates data,4*Frames.headers data+8*nodes data,
        a.tests+scriptCharge Frames.carries data+Frames.headers data+2*nodes data⟩ := by
  have depth := (depth_le data).trans le
  simp only [link,Stream.link,observe_eq data ok N le,linkNode_prefix data N depth,
    linkNode_tests data N depth]

/-- The second copy of the transfer allowance now pays for carry,
list-pop and return tests. Traffic on both scratch tapes is separate. -/
theorem link_script (t N g m : ℕ) (o : Outline (t+1) k)
    (ds : List (PairData ((k+1)+(k+1)) n))
    (le : nodes (description n m o) ≤ N) (tail : List Bool) :
    let w := (Stream.produce n m o).value.script tail
    let a := Stream.link t N g m (pairs o) ds w.1
    let z := link t N g m (pairs o) ds w.1
    let D := total (fun _ => 1) (openTree o)
    z = ⟨a.out,total (TableTape.Raw.nodeCost m) (openTree o),
      4*Frames.headers (description n m o)+8*D,
      a.tests+total (TableTape.Raw.nodeTests m) (openTree o)+Frames.headers (description n m o)+2*D⟩ ∧
    z.control ≤ w.2+z.value.reads := by
  let data := description n m o
  have h := (Stream.link t N g m (pairs o) ds (tape data ++ tail)).small
  have c := return_room data
  have reads : (Stream.link t N g m (pairs o) ds (tape data ++ tail)).out.reads =
      (tape data).length := by
    simp only [Stream.link,linkNode_prefix data N ((depth_le data).trans le)]
  simp only [Stream.write_eq]
  rw [link_tape t N g m (pairs o) ds (description n m o) (Frames.description_fits n m o) le tail]
  constructor
  · simp only [Frames.description_gates,Frames.description_carries,description_nodes]
  · have allowance {f r l u v d : ℕ} (hf : f ≤ r) (hc : u+v+2*d ≤ l) (hr : r = l) :
        f+u+v+2*d ≤ l+r := by omega
    exact allowance h c reads

theorem motion {b : ℕ} (n m : ℕ) (o : Outline b k) :
    4*Frames.headers (description n m o) + 8*total (fun _ => 1) (openTree o) ≤
      16*total (fun _ => 1) (openTree o) +
      24*total (localVisits (base m : Word m)) (openTree o) := by
  have h := Frames.header_motion n m o
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.link_tape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.link_script
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.motion
