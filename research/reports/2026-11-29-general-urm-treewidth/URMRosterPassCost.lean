import URMRosterSchedule
import URMFrameTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
open KeyBits Emit.Feed
open Stream.Returns (Head)
open Sequential.Serial.Memory
open Linker.Producer

variable {b : ℕ} (a : Head) (ha : a.live.length = b)

/-- Include the marker writes in the actual pass cost. The
remaining entries are the callback and serial test charges. -/
def singleCost (xs : List (State b)) :=
  Feeder.unaryCost xs + (xs.map fun u => setup a u + Align.oneBill u.2.2).sum

def testSum (u : State b) (ys : List (State b)) :=
  (ys.map fun v => pairSetup a u v + Align.twoBill u.2.2 v.2.2).sum

def pairCost (xs ys : List (State b)) :=
  Feeder.nestCost xs ys + (xs.map fun u => testSum a u ys).sum

include ha in
theorem singleCost_le (xs : List (State b)) (good : ∀ u ∈ xs, Good u) :
    singleCost a xs ≤ TableTape.Child.twice Frame.payment xs + onAdd xs := by
  have h : 2*xs.length+(xs.map fun u => setup a u + Align.oneBill u.2.2).sum ≤
      (xs.map oneRow).sum := by
    induction xs with
    | nil => simp
    | cons u xs ih =>
      have rest := ih (fun y hy => good y (List.mem_cons_of_mem _ hy))
      have first := (serve_eq a ha u (good u (by simp))).2
      simp only [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
      omega
  simp only [singleCost,Feeder.unaryCost,onAdd,Nat.add_assoc]
  omega

include ha in
theorem testSum_le (u : State b) (hu : Good u) (ys : List (State b))
    (good : ∀ v ∈ ys, Good v) :
    4*ys.length+testSum a u ys ≤ (ys.map (budget u)).sum+(ys.map (twoRows u)).sum := by
  unfold testSum
  induction ys with
  | nil => simp
  | cons v ys ih =>
    have rest := ih (fun y hy => good y (List.mem_cons_of_mem _ hy))
    have first := (servePair_eq a ha u v hu (good v (by simp))).2
    simp only [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
    omega

include ha in
theorem pairCost_le (xs ys : List (State b)) (hx : ∀ u ∈ xs, Good u) (hy : ∀ v ∈ ys, Good v) :
    pairCost a xs ys ≤ TableTape.Child.twice Frame.payment xs +
      xs.length * TableTape.Child.twice Frame.payment ys +
      Emit.Feed.reserve xs ys + onJoin xs ys := by
  have h : xs.length*(4*ys.length)+(xs.map fun u => testSum a u ys).sum ≤
      Emit.Feed.reserve xs ys + onJoin xs ys := by
    unfold Emit.Feed.reserve onJoin
    induction xs with
    | nil => simp
    | cons u xs ih =>
      have rest := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      have first := testSum_le a ha u (hx u (by simp)) ys hy
      simp only [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
      omega
  unfold pairCost Feeder.nestCost
  rw [Nat.mul_add]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.singleCost_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.testSum_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.pairCost_le
