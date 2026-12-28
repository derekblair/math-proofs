import URMSlotTables
import URMSlotBudget

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots
open Stream.Returns (Head)
open Linker.Producer
variable {b : ℕ} {α : Type}

structure Client (α : Type) where
  insert : ℕ → Head → α → α
  pair : Bool × Head × Head → α → α

/-- Grouped postorder walk on the actual supplied child tapes.
Only the outer input has new clocks. Even the right subtree of a
join receives the clocks from the completed left subtree. -/
def sweep (a : Head) (c : Client α) (tape : Tree b → List Bool) : Tree b → Acc α → Acc α
  | .empty, s => s
  | .add i t, s => readOne a (c.insert i.val) (tape t) (sweep a c tape t s)
  | .drop _ t, s => sweep a c tape t s
  | .edge _ _ _ _ _ t, s => sweep a c tape t s
  | .join l r, s =>
    readTwo a c.pair (tape l) (tape r)
      (sweep a c tape r (sweep a c tape l s))

def reference (m : ℕ) (c : Client α) : Tree b → α → α
  | .empty, z => z
  | .add i t, z =>
    (keys m t).foldr (fun u => c.insert i.val (wordOf u)) (reference m c t z)
  | .drop _ t, z => reference m c t z
  | .edge _ _ _ _ _ t, z => reference m c t z
  | .join l r, z =>
    (keys m l).foldr (fun u y => (keys m r).foldr (fun v => c.pair (pairOf u v)) y)
      (reference m c r (reference m c l z))

def nodeFee (a : Head) (m : ℕ) : Tree b → ℕ
  | .add _ t => oneFee a (keys m t)
  | .join l r => twoFee a (keys m l) (keys m r)
  | _ => 0

theorem sweep_eq (a : Head) (ha : a.live.length = b) (m : ℕ) (c : Client α)
    (tape tail : Tree b → List Bool)
    (packed : ∀ t, tape t = TableTape.pack (keys m t) ++ tail t)
    (t : Tree b) (z : α) (p : ℕ) :
    sweep a c tape t (synced b z p) =
      synced b (reference m c t z) (p+total (nodeFee a m) t) := by
  induction t generalizing z p with
  | empty => rfl
  | drop _ t ih | edge _ _ _ _ _ t ih =>
    simp only [sweep,reference,total,nodeFee,add_zero,ih]
  | add i t ih =>
    rw [sweep,ih,packed t,readOne_eq a ha _ _ (rows_good m t)]
    simp only [reference,total,nodeFee,add_assoc]
  | join l r il ir =>
    rw [sweep,il,ir,packed l,packed r,readTwo_eq a ha _ _ _ (rows_good m l) (rows_good m r)]
    simp only [reference,total,nodeFee,add_assoc]

theorem nodeFee_le (a : Head) (m : ℕ) (t : Tree b) :
    nodeFee a m t ≤ scheduled a m t := by
  cases t with
  | empty | drop | edge => exact le_rfl
  | add i t =>
    rw [nodeFee,scheduled,oneFee,singleCost,add_comm]
    exact Nat.add_le_add_left (List.sum_le_sum fun _ _ => Nat.le_add_right _ _) _
  | join l r =>
    rw [nodeFee,scheduled,twoFee,pairCost,add_comm]
    apply Nat.add_le_add_left
    apply List.sum_le_sum
    intro u _
    unfold innerFee testSum
    exact List.sum_le_sum fun _ _ => Nat.le_add_right _ _

theorem sweep_le (a : Head) (m : ℕ) (t : Tree b) :
    total (nodeFee a m) t ≤ total (scheduled a m) t :=
  TableTape.Child.total_le _ _ (nodeFee_le a m) t

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.sweep_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.nodeFee_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.sweep_le
