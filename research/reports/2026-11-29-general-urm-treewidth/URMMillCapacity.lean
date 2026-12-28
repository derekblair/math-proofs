import URMMillSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

theorem move_capacity {s t : State} {p d r : ℕ} (go : move s = some (p,t)) (ok : fits d r s) :
    capacity d r t = capacity d r s := by
  obtain ⟨q,⟨ys,f⟩,⟨bs,g⟩,⟨xs,i⟩,⟨zs,k⟩,⟨us,j⟩,⟨vs,m⟩⟩ := s
  cases q with
  | halt => cases go
  | load =>
    cases ys <;> simp only [move,getBit] at go <;> cases go <;>
      simp only [fits,List.length_nil,List.length_cons] at ok <;>
      simp (disch := omega) only [capacity,pop_cells,push_cells]
  | pick =>
    cases bs <;> simp only [move,getBit] at go <;> cases go <;>
      simp only [capacity,pop_cells]
  | clear =>
    cases xs <;> simp only [move,getBit] at go <;> cases go <;>
      simp only [capacity,pop_cells]
  | seed =>
    cases xs <;> simp only [move,getBit] at go <;> cases go <;>
      simp only [fits,List.length_nil,List.length_cons] at ok <;>
      simp (disch := omega) only [capacity,pop_cells,push_cells]
  | row =>
    cases xs <;> cases zs <;> simp only [move,getBit,Spindle.popZero] at go <;> cases go <;>
      simp only [fits,List.length_nil,List.length_cons] at ok <;>
      simp (disch := omega) only [capacity,pop_cells,push_cells]
  | back =>
    cases us <;> cases vs <;> simp only [move,getBit,Spindle.popZero] at go <;> cases go <;>
      simp only [fits,List.length_nil,List.length_cons] at ok <;>
      simp (disch := omega) only [capacity,pop_cells,push_cells]

theorem Path.capacity_eq {s t : State} {j w d r : ℕ} (tr : Path s j w t) (ok : fits d r s) :
    capacity d r t = capacity d r s := by
  induction tr with
  | nil => rfl
  | cons go _ ih => exact (ih (move_fits go ok)).trans (move_capacity go ok)

theorem footprint_le (s : State) (d r : ℕ) : footprint s ≤ capacity d r s := by
  unfold footprint capacity coveredCells
  repeat' first | apply Nat.add_le_add | exact le_max_right _ _

theorem start_capacity (xs ys : List Bool) (f : Words) :
    capacity xs.length ys.length (start xs ys f) ≤
      footprint (start xs ys f)+3*xs.length+ys.length := by
  simp only [capacity,coveredCells,start,mount,input,Spindle.cells,List.length_nil,footprint]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.move_capacity
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.Path.capacity_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.footprint_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.start_capacity
