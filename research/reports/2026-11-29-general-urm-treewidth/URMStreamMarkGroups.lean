import URMStreamMarkCost
import URMProducerLayers

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
open Linker Linker.Producer
variable {b w n m : ℕ} {α : Type}

theorem seed_headers (xs : Actions w n m) : seedHeaders xs = xs.length+1 := by
  simp only [seedHeaders,listPrice,Marks.zero_sum,add_zero]

/-- Apart from its actions, each group costs one parent mark and
one local stop. A left row at a join has one more such pair per
right row, even if none of those pairs emits anything. -/
theorem across_headers (us : List (State b)) (step : State b → BranchGroup b α)
    (cost : α → ℕ) (extra : ℕ)
    (ok : ∀ u, cost (step u).actions = (step u).states.length+1+2*extra) :
    listPrice cost (across us step).actions =
      (across us step).states.length+1+2*(us.length+us.length*extra) := by
  induction us with
  | nil => simp [listPrice,across]
  | cons u us ih =>
    simp only [listPrice,across,List.map_cons,List.length_cons,List.sum_cons,
      List.flatMap_cons,List.length_append,ok,Nat.succ_mul] at ih ⊢
    omega

theorem single_headers (us : List (State b)) (step : State b → BranchGroup b (Actions w n m))
    (ok : ∀ u, (step u).actions.length = (step u).states.length) :
    listPrice seedHeaders (across us step).actions =
      (across us step).states.length+1+2*us.length := by
  simpa only [mul_zero,add_zero] using
    across_headers us step seedHeaders 0 (fun u => by rw [seed_headers,ok,mul_zero,add_zero])

theorem add_headers (w n m : ℕ) (x : Fin b) (t : Tree b) :
    listPrice seedHeaders ((keys m t).map fun u => fixedSeeds w n (m := m) (introduce x u)) =
      (rawStates m (.add x t)).length+1+2*(keys m t).length := by
  have h := single_headers (keys m t) (addGroup w n m x) (fun u => by
    simp only [addGroup,fixedGroup,fixedSeeds,List.length_map])
  rw [add_layer] at h
  exact h

theorem drop_headers (w n m : ℕ) (x : Fin b) (t : Tree b) :
    listPrice seedHeaders ((keys m t).map fun u => fixedSeeds w n (m := m) (forget x u)) =
      (rawStates m (.drop x t)).length+1+2*(keys m t).length := by
  have h := single_headers (keys m t) (dropGroup w n m x) (fun u => by
    simp only [dropGroup,fixedGroup,fixedSeeds,List.length_map])
  rw [drop_layer] at h
  exact h

theorem edge_headers (n m : ℕ) (e : Bus w) (x y : Fin b) (t : Tree b) :
    listPrice seedHeaders ((keys m t).map (edgeSeeds n m e x y)) =
      (rawStates m (.edge x y false true 0 t)).length+1+2*(keys m t).length := by
  have h := single_headers (keys m t) (edgeGroup n m e x y) (fun u => by
    simp only [edgeGroup,List.length_map,List.length_append])
  rw [edge_layer] at h
  exact h

theorem join_headers (w n m : ℕ) (l r : Tree b) :
    listPrice (listPrice seedHeaders) ((keys m l).map fun u =>
      (keys m r).map fun v => fixedSeeds w n (m := m) (Program.join u v)) =
      (rawStates m (.join l r)).length+1+2*((keys m l).length+(keys m l).length*(keys m r).length) := by
  have h := across_headers (keys m l) (fun u => across (keys m r) (joinGroup w n m u))
    (listPrice seedHeaders) (keys m r).length (fun u =>
      single_headers (keys m r) (joinGroup w n m u) (fun v => by
        simp only [joinGroup,fixedGroup,fixedSeeds,List.length_map]))
  rw [join_layer] at h
  exact h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.seed_headers
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.across_headers
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.single_headers
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.add_headers
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.drop_headers
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.edge_headers
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.join_headers
