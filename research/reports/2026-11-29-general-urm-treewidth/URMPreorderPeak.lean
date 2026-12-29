import URMPreorderTurn

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
open URMTreewidth
open Forest.Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)
variable {b d : ℕ}

/-- Charge the maximum of a dispatch pause and an elementary
turn pause. Both use the same three tapes. -/
def sample (r : Bank b d) (n : ℕ) (h : Head) (g : List Bool) (i j : ℕ) :=
  let x := beginAt r h g
  max (space (run i x)) (turning (run n x) j)

def limit (c : NiceTD (Bus d)) (r : Bank b d) (xs f g : List Bool) :=
  let y := (translate c r).bits.length
  y + xs.length + max ((treeBits c).length+f.length) y +
    max g.length (pending c * width b d)

theorem capacity_eq (c : NiceTD (Bus d)) (r : Bank b d) (xs f g : List Bool) :
    capacity (finishAt c r xs f g) = limit c r xs f g := by
  simp only [capacity,finishAt,limit,cells,List.length_reverse,List.length_append,
    List.length_nil,stale_length]
  omega

theorem sample_peak (c : NiceTD (Bus d)) (r : Bank (b+1) d) (xs f g : List Bool) :
    let h : Head := ⟨treeBits c ++ xs,f⟩
    let z := sample r c.nodeCount h g
    (∀ i j, z i j ≤ limit c r xs f g) ∧
      z c.nodeCount (2*(translate c r).bits.length+1) = limit c r xs f g := by
  intro h z
  let x := beginAt r h g
  let y := finishAt c r xs f g
  have endRun : run c.nodeCount x = y := complete c r xs f g
  have halt : (run c.nodeCount x).bank = none := by rw [endRun] <;> rfl
  have cap : capacity y = limit c r xs f g := capacity_eq c r xs f g
  have bound (i j : ℕ) : z i j ≤ limit c r xs f g := by
    have prev := run_peak x c.nodeCount i halt
    change max (space (run i x)) (turning (run c.nodeCount x) j) ≤ _
    rw [endRun] at prev ⊢
    rw [← cap]
    refine max_le (prev.trans ?_) ((turn_peak y).1 j)
    unfold space capacity
    omega
  refine ⟨bound,le_antisymm (bound _ _) ?_⟩
  change _ ≤ max (space (run c.nodeCount x)) (turning (run c.nodeCount x) _)
  rw [endRun,← cap]
  have len : y.out.length = (translate c r).bits.length := by
    simp only [y,finishAt,List.length_reverse]
  rw [← len,(turn_peak y).2]
  exact le_max_right _ _

/-- Include the two name words, two address buses, active and
replacement banks and one serialization register as fixed reserves.
This excludes the internal wires of seek and store. -/
def registers (b d : ℕ) := 3*width b d + 2*b + 2*d

theorem bound (c : NiceTD (Bus d)) (r : Bank (b+1) d) (xs f g : List Bool) (i j : ℕ) :
    sample r c.nodeCount ⟨treeBits c ++ xs,f⟩ g i j ≤
      (treeBits c ++ xs).length+f.length+2*(translate c r).bits.length+g.length+
        c.nodeCount*width (b+1) d := by
  refine ((sample_peak c r xs f g).1 i j).trans ?_
  have h := Nat.mul_le_mul_right (width (b+1) d) ((pending_le c).1.trans (pending_le c).2)
  rw [List.length_append]
  unfold limit
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.capacity_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.sample_peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.bound
