import URMPeakCollect

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
open Stream.Returns (Head)
open Sequential.Serial.Ribbon hiding inspect
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks)

/-- During the width fork retain the partial output. During the
subsequent turn retain the other three heads of the fork, even empty
ones. The pause index is an observation, never supplied to the writer. -/
def stampCut (d : Head) (t : List Bool) (i : ℕ) :=
  let z := clock d
  max (Spindle.ForkStep.size (Spindle.ForkStep.after .one i
      (Spindle.ForkStep.start d [] [] []))+t.length)
    (turnCut z.made ⟨t,[]⟩ i+cells z.kept+cells z.left+cells z.right)

theorem stampCut_le (d : Head) (t : List Bool) (i : ℕ) :
    stampCut d t i ≤ cells d+3*d.live.length+(t.length+d.live.length) := by
  have fork := (Spindle.ForkStep.room .one d [] [] []).1 i
  simp only [Spindle.ForkStep.capacity,List.length_nil,Nat.zero_max] at fork
  have total : Spindle.forkSize (clock d) ≤ cells d+3*d.live.length := by
    rw [clock,Spindle.ForkStep.execute_one]
    simpa only [List.length_nil,add_zero] using
      (Spindle.forkHeads_spec (fun _ _ => true) d [] [] []).2.2.2.2.2
  have turn : turnCut (clock d).made ⟨t,[]⟩ i ≤
      cells (clock d).made + (t.length+d.live.length) := by
    refine (Spindle.ForkStep.Turn.turn_room (clock d).made ⟨t,[]⟩ i).2.2.2.trans ?_
    simp only [(clock_eq d).2.1,cells,marks,List.length_replicate,List.length_nil]
    omega
  unfold Spindle.forkSize at total
  unfold stampCut
  exact max_le (by omega) (by omega)

/-- For an edge, follow the three actual partial outputs. For a bag,
one stamp suffices. Count the literal pushes at the full output. -/
def strideCut (edge : Bool) (d : Head) (t : List Bool) (i : ℕ) :=
  let x := Stride.stamp d t
  let y := Stride.stamp x.1 x.2.1
  let z := if edge then Stride.edge d t else Stride.bag d t
  let peak := if edge then
      max (stampCut x.1 x.2.1 i) (stampCut y.1 y.2.1 i)
    else 0
  max (max (stampCut d t i) peak) (cells z.1+z.2.1.length)

theorem bagCut_le (d : Head) (j i : ℕ) :
    strideCut false d (marks j) i ≤ cells d+3*d.live.length+(2+d.live.length+j) := by
  have a := stampCut_le d (marks j) i
  have len (n : ℕ) : (marks n).length = n := List.length_replicate
  simp only [strideCut,Bool.false_eq_true,if_false,Stride.bag_eq,len] at a ⊢
  omega

theorem edgeCut_le (d : Head) (j i : ℕ) :
    strideCut true d (marks j) i ≤ cells d+3*d.live.length+(1+3*d.live.length+j) := by
  have a := stampCut_le d (marks j) i
  have b := stampCut_le d (marks (d.live.length+j)) i
  have c := stampCut_le d (marks (d.live.length+(d.live.length+j))) i
  have len (n : ℕ) : (marks n).length = n := List.length_replicate
  simp only [strideCut,if_true,Stride.edge_eq,Stride.stamp_eq,len] at a b c ⊢
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.stampCut_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.bagCut_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.edgeCut_le
