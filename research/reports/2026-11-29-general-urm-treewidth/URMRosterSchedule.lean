import URMRosterSupply
import URMFeedNest

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
open KeyBits Emit.Feed
open Stream.Returns (Head)
open Sequential.Serial.Memory
open Linker.Producer

variable {b : ℕ} {α : Type} (a : Head) (ha : a.live.length = b)

/-- No positions or suffixes are given to the client. The two
round trips deliver the payloads and cached predicate in fold order.
The callbacks and interprocedural handoffs are still grouped. -/
def singleRun (step : Head → α → α) (bs xs : List Bool) (z : α) :=
  Feeder.unary (fun x => step (serve a x).1) bs xs z

def pairRun (step : Bool × Head × Head → α → α) (bs cs xs ys : List Bool) (z : α) :=
  Feeder.nest (fun x y => step (servePair a x y).1) bs cs xs ys z

include ha in
theorem singleRun_eq (step : Head → α → α) (us : List (State b))
    (hu : ∀ u ∈ us, Good u) (xs : List Bool) (z : α) :
    singleRun a step (Frame.marks b) (TableTape.pack us ++ xs) z =
      ⟨us.foldr (fun u => step (wordOf u)) z,Frame.marks b,
        TableTape.pack us ++ xs,[],Feeder.unaryCost us⟩ := by
  rw [singleRun,Feeder.unary_eq _ us hu]
  have same (ws : List (State b)) (good : ∀ u ∈ ws, Good u) :
      ws.foldr (fun u => step (serve a (marked u [] [])).1) z =
      ws.foldr (fun u => step (wordOf u)) z := by
    induction ws with
    | nil => rfl
    | cons u ws ih =>
      rw [List.foldr_cons,List.foldr_cons,(serve_eq a ha u (good u (by simp))).1,
        ih (fun t ht => good t (List.mem_cons_of_mem _ ht))]
  rw [same us hu]

include ha in
theorem pairRun_eq (step : Bool × Head × Head → α → α) (us vs : List (State b))
    (hu : ∀ u ∈ us, Good u) (hv : ∀ v ∈ vs, Good v) (xs ys : List Bool) (z : α) :
    pairRun a step (Frame.marks b) (Frame.marks b)
        (TableTape.pack us ++ xs) (TableTape.pack vs ++ ys) z =
      ⟨us.foldr (fun u t => vs.foldr (fun v => step (pairOf u v)) t) z,
        Frame.marks b,Frame.marks b,TableTape.pack us ++ xs,TableTape.pack vs ++ ys,
        Feeder.nestCost us vs⟩ := by
  let visit := fun (u v : State b) => step (servePair a (marked u [] []) (marked v [] [])).1
  have inside (u : State b) (ok : Good u) (t : α) :
      vs.foldr (visit u) t = vs.foldr (fun v => step (pairOf u v)) t := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.foldr_cons,List.foldr_cons,ih (fun y h => hv y (List.mem_cons_of_mem _ h))]
      simp only [visit,(servePair_eq a ha u v ok (hv v (by simp))).1]
  have outside (ws : List (State b)) (good : ∀ u ∈ ws, Good u) :
      ws.foldr (fun u t => vs.foldr (visit u) t) z =
        ws.foldr (fun u t => vs.foldr (fun v => step (pairOf u v)) t) z := by
    induction ws with
    | nil => rfl
    | cons u ws ih =>
      rw [List.foldr_cons,List.foldr_cons,inside u (good u (by simp)),
        ih (fun t ht => good t (List.mem_cons_of_mem _ ht))]
  rw [pairRun,Feeder.nest_eq _ us vs hu hv,← outside us hu] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.singleRun_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.pairRun_eq
