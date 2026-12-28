import URMRosterPassCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots
open Stream.Returns (Head)
open Sequential.Serial.Memory.Frame (marks)
open Emit.Feed (marked)
open Emit.Feed.Feeder (unary nest unary_eq nest_eq unaryCost nestCost)
variable {α β γ : Type} {b : ℕ}

/-- At the table boundary both clocks are returned, even when
only the first was used. Client work beyond delivery is separate. -/
structure Acc (α : Type) where
  value : α
  left : List Bool
  right : List Bool
  work : ℕ

def synced (b : ℕ) (z : α) (p : ℕ) : Acc α := ⟨z,marks b,marks b,p⟩

def chargeStep (step : β → α → α) (y : β × ℕ) (s : α × ℕ) :=
  (step y.1 s.1,s.2+y.2)

theorem chargeFold (xs : List γ) (f : γ → α × ℕ → α × ℕ) (g : γ → α → α)
    (c : γ → ℕ) (h : ∀ x ∈ xs, ∀ z p, f x (z,p) = (g x z,p+c x)) (z : α) (p : ℕ) :
    xs.foldr f (z,p) = (xs.foldr g z,p+(xs.map c).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons,ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      h x (by simp),List.foldr_cons,List.map_cons,List.sum_cons]
    rw [add_assoc,add_comm _ (c x)]

variable (a : Head) (ha : a.live.length = b)

def readOne (step : Head → α → α) (xs : List Bool) (s : Acc α) : Acc α :=
  let t := unary (fun x => chargeStep step (serve a x)) s.left xs (s.value,s.work)
  ⟨t.value.1,t.slots,s.right,t.value.2+t.cost⟩

def readTwo (step : Bool × Head × Head → α → α) (xs ys : List Bool) (s : Acc α) : Acc α :=
  let t := nest (fun x y => chargeStep step (servePair a x y))
    s.left s.right xs ys (s.value,s.work)
  ⟨t.value.1,t.leftSlots,t.rightSlots,t.value.2+t.cost⟩

def oneFee (us : List (State b)) := (us.map (setup a)).sum+unaryCost us

def innerFee (vs : List (State b)) (u : State b) := (vs.map (pairSetup a u)).sum

def twoFee (us vs : List (State b)) := (us.map (innerFee a vs)).sum+nestCost us vs

include ha in
theorem readOne_eq (step : Head → α → α) (us : List (State b)) (hu : ∀ u ∈ us, Good u)
    (xs : List Bool) (z : α) (p : ℕ) :
    readOne a step (TableTape.pack us ++ xs) (synced b z p) =
      synced b (us.foldr (fun u => step (wordOf u)) z) (p+oneFee a us) := by
  simp only [readOne,synced,unary_eq (fun x => chargeStep step (serve a x)) us hu]
  have h := chargeFold us (fun u => chargeStep step (serve a (marked u [] [])))
    (fun u => step (wordOf u)) (setup a)
    (by
      intro u ok y q
      simp only [chargeStep,(serve_eq a ha u ok).1,setup]) z p
  simp only [h,oneFee,add_assoc]

include ha in
theorem readTwo_eq (step : Bool × Head × Head → α → α) (us vs : List (State b))
    (hu : ∀ u ∈ us, Good u) (hv : ∀ v ∈ vs, Good v)
    (xs ys : List Bool) (z : α) (p : ℕ) :
    readTwo a step (TableTape.pack us ++ xs) (TableTape.pack vs ++ ys) (synced b z p) =
      synced b (us.foldr (fun u y => vs.foldr (fun v => step (pairOf u v)) y) z)
        (p+twoFee a us vs) := by
  let visit := fun (u v : State b) =>
    chargeStep step (servePair a (marked u [] []) (marked v [] []))
  have h := chargeFold us (fun u y => vs.foldr (visit u) y)
    (fun u y => vs.foldr (fun v => step (pairOf u v)) y) (innerFee a vs)
    (by
      intro u ok y q
      apply chargeFold vs (visit u) (fun v => step (pairOf u v)) (pairSetup a u)
      intro v good t k
      simp only [visit,chargeStep,(servePair_eq a ha u v ok (hv v good)).1,pairSetup]) z p
  simp only [readTwo,synced,nest_eq (fun x y => chargeStep step (servePair a x y)) us vs hu hv]
  unfold visit at h
  simp only [h,twoFee,add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.chargeFold
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.readOne_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.readTwo_eq
