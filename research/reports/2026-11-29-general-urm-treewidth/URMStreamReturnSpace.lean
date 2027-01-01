import URMStreamMarkVisits

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns
open Linker Linker.Template Linker.Producer Frames
open TableTape.Tags (scriptCharge)
variable {b w k n m : ℕ}

/-- One return per node, including the final stop. -/
def nodes : Script b w n m → ℕ
  | .leaf _ _ => 1
  | .one c _ _ => nodes c + 1
  | .two l r _ _ => nodes l + nodes r + 1

theorem description_nodes (n m : ℕ) (o : Outline b k) :
    nodes (description n m o) = total (fun _ => 1) (openTree o) := by
  induction o <;> simp_all only [description,nodes,openTree,total]

theorem depth_le (data : Script b w n m) : Template.depth data ≤ nodes data := by
  induction data <;> simp only [Template.depth,nodes] <;> omega

/-- In addition to the list stops and marks and the row carries,
reserve both bits of each node marker for dispatch on return. -/
theorem return_room (data : Script b w n m) :
    scriptCharge carries data + headers data + 2*nodes data ≤ (tape data).length := by
  have seed := Marks.header_bound (seedField w n m) (fun _ => 0) (fun _ => Nat.zero_le _)
  have one := Marks.header_bound (series (seedField w n m)) seedHeaders seed
  have two := Marks.header_bound (series (series (seedField w n m))) (listPrice seedHeaders) one
  induction data with
  | leaf us xs =>
    have h := payload_room us
    have g : seedHeaders xs ≤ ((series (seedField w n m)).write xs).length := seed xs
    simp only [scriptCharge,headers,nodes,tape,List.length_cons,List.length_append]
    omega
  | one c us xs ih =>
    have h := payload_room us
    have g := one xs
    simp only [scriptCharge,headers,nodes,tape,List.length_cons,List.length_append]
    omega
  | two l r us xs il ir =>
    have h := payload_room us
    have g := two xs
    simp only [scriptCharge,headers,nodes,tape,List.length_cons,List.length_append]
    omega

/-- Contents to the right of the head immediately before returning
to the caller. The caller's two live bits are excluded. At a join
the return from the left child frees both cells for the right tag. -/
def residue : Script b w n m → List Bool → List Bool
  | .leaf _ _, r => r
  | .one c _ _, r => true::false::residue c r.tail.tail
  | .two l d _ _, r => true::true::residue d (residue l r.tail.tail)

theorem residue_length (data : Script b w n m) (r : List Bool) :
    (residue data r).length + 2 = max (r.length+2) (2*Template.depth data) := by
  induction data generalizing r with
  | leaf => simp only [residue,Template.depth] <;> omega
  | one c us xs ih =>
    have h := ih r.tail.tail
    simp only [residue,Template.depth,List.length_cons,List.length_tail] at h ⊢
    omega
  | two l d us xs il ir =>
    have a := il r.tail.tail
    have z := ir (residue l r.tail.tail)
    simp only [residue,Template.depth,List.length_cons,List.length_tail] at a z ⊢
    omega

/-- The stop is pushed above the caller's stack and popped last. -/
theorem extent (data : Script b w n m) (r : List Bool) :
    (false::false::residue data r.tail.tail).length =
      max r.length (2*Template.depth data) := by
  have h := residue_length data r.tail.tail
  have d : 0 < Template.depth data := by cases data <;> simp [Template.depth]
  simp only [List.length_tail,List.length_cons] at h ⊢
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.description_nodes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.depth_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.return_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.residue_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.extent
