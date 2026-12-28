import URMHeadRead
import URMSequentialProgram

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing
variable {α : Type} {d : ℕ}

def port (p : Layout α d) (s xs : List Bool) : Readout α × List Bool :=
  let y := draw d ⟨s,xs⟩
  (⟨p.parse y.1,y.2.src,d⟩,y.2.saved)

theorem read_size (p : Layout α d) (xs : List Bool) : (fetch p xs).reads = d := by
  change (pull d xs).reads = d
  clear p
  induction d generalizing xs with
  | zero => rfl
  | succ d ih => simp only [pull,ih]

theorem port_eq (p : Layout α d) (s xs : List Bool) :
    (port p s xs).1 = fetch p xs := by
  obtain ⟨bits,rest,_,_⟩ := draw_spec d ⟨s,xs⟩
  have count := read_size p xs
  simp only [port,bits,rest,fetch] at count ⊢
  rw [count]

theorem port_space (p : Layout α d) (s xs : List Bool) :
    let c := Cursor.mk (port p s xs).2 (fetch p xs).rest
    contents c = contents ⟨s,xs⟩ ∧ c.saved.length ≤ s.length+d := by
  obtain ⟨_,rest,inv,space⟩ := draw_spec d ⟨s,xs⟩
  change (draw d ⟨s,xs⟩).2.src = (fetch p xs).rest at rest
  rw [← rest]
  exact ⟨inv,space⟩

theorem port_home (p : Layout α d) (xs : List Bool) :
    rewind d ⟨(port p [] xs).2,(port p [] xs).1.rest⟩ = ⟨[],xs⟩ :=
  read_home d xs

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.read_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.port_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.port_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.port_home
