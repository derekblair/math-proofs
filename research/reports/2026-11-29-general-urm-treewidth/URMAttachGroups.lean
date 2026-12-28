import URMAttachKeys

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open Linker Linker.Producer KeyBits.Canon
variable {α : Type} {b w h n m : ℕ}

/-- One group per child row, even when the group has no actions.
Lifting the group by a multiplier does not change its length. -/
theorem across_length (xs : Entries w h n m) (us : List (State b))
    (step : State b → BranchGroup b α) (f : α → List (Linker.Task w h n m))
    (len : xs.length = us.length)
    (ok : ∀ u, (f (step u).actions).length = (step u).states.length) :
    (Linker.attach xs ((across us step).actions.map f)).length =
      (across us step).states.length := by
  induction us generalizing xs with
  | nil => cases xs <;> rfl
  | cons u us ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      change (((f (step u).actions).map (Linker.Task.times x.2)) ++
          Linker.attach xs ((across us step).actions.map f)).length =
        ((step u).states ++ (across us step).states).length
      rw [List.length_append,List.length_map,ok,ih xs (Nat.succ.inj len),List.length_append]

def Parallel (g : BranchGroup b (Actions w n m)) := g.actions.length = g.states.length

theorem fixed_parallel (w n i : ℕ) (xs : URMChoice.Rows (State b) (Word m)) :
    Parallel (fixedGroup w n i xs) := by
  simp only [Parallel,fixedGroup,fixedSeeds,List.length_map]

theorem edge_parallel (n m : ℕ) (e : Bus w) (x y : Fin b) (u : State b) :
    Parallel (edgeGroup n m e x y u) := by
  simp only [Parallel,edgeGroup,List.length_map,List.length_append]

theorem unary_length (xs : Entries w h n m) (us : List (State b))
    (step : State b → BranchGroup b (Actions w n m))
    (len : xs.length = us.length) (ok : ∀ u, Parallel (step u)) :
    (unary xs (across us step).actions).length = (across us step).states.length := by
  apply across_length xs us step (fun g => g.map (startTask h)) len
  intro u
  rw [List.length_map]
  exact ok u

theorem binary_length (xs ys : Entries w h n m) (us vs : List (State b))
    (left : xs.length = us.length) (right : ys.length = vs.length) :
    let g := across us (fun u => across vs (joinGroup w n m u))
    (binary xs ys g.actions).length = g.states.length := by
  apply across_length xs us (fun u => across vs (joinGroup w n m u)) (unary ys) left
  intro u
  apply unary_length ys vs (joinGroup w n m u) right
  intro v
  exact fixed_parallel w n (joinVisits u.2.2 v.2.2) (rawJoin (R := Word m) u v)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.across_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.fixed_parallel
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.edge_parallel
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.unary_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.binary_length
