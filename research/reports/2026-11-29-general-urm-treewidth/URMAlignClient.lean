import URMAlignFilter
import URMSlotNamed

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
open Linker.Producer
variable {b : ℕ} {α : Type}

theorem insert_gates (u : State b) : (insertInput u.2.2).gates = insertCharge u.2.2 := by
  have h := congrArg Tally.gates (insertList_eq u.2.2)
  exact h

theorem join_gates (u v : State b) :
    (joinInput u.2.2 v.2.2).gates = joinCharge u.2.2 v.2.2 := by
  have h := congrArg Tally.gates (joinList_eq u.2.2 v.2.2)
  exact h

/-- Consume one whole admitted tape per group. The consumer can
stream the results, so no list of all tapes is required. -/
structure Sink (α : Type) where
  add : ℕ → List Bool → α → α
  pair : List Bool → α → α

def send (f : List Bool → α → α) (t : Tally (List Bool)) (s : α × ℕ) :=
  (f t.value s.1,s.2+t.gates)

def client (b : ℕ) (c : Sink α) : Slots.Client (α × ℕ) where
  insert i x := send (c.add i) (insert b x)
  pair args := send c.pair (join b args)

variable (c : Sink α)

def addTo (i : ℕ) (u : State b) := c.add i (insertInput u.2.2).value
def joinTo (u v : State b) := c.pair (joinInput u.2.2 v.2.2).value

def oneSum (xs : List (State b)) := (xs.map fun u => oneBill u.2.2).sum
def rowSum (ys : List (State b)) (u : State b) := (ys.map fun v => twoBill u.2.2 v.2.2).sum
def pairSum (xs ys : List (State b)) := (xs.map (rowSum ys)).sum

theorem add_fold (i : ℕ) (xs : List (State b)) (good : ∀ u ∈ xs, Good u) (z : α) (p : ℕ) :
    xs.foldr (fun u => (client b c).insert i (wordOf u)) (z,p) =
      (xs.foldr (addTo c i) z,p+oneSum xs) := by
  unfold oneSum
  apply Slots.chargeFold xs _ _ (fun u => oneBill u.2.2)
  intro u h y q
  simp only [client,send,insert_eq u (good u h),extraWork,addTo,oneBill,insert_gates]

theorem pair_fold (xs ys : List (State b))
    (hu : ∀ u ∈ xs, Good u) (hv : ∀ v ∈ ys, Good v) (z : α) (p : ℕ) :
    xs.foldr (fun u t => ys.foldr (fun v => (client b c).pair (pairOf u v)) t) (z,p) =
      (xs.foldr (fun u t => ys.foldr (joinTo c u) t) z,p+pairSum xs ys) := by
  unfold pairSum
  apply Slots.chargeFold xs _ _ (rowSum ys)
  intro u h y q
  unfold rowSum
  apply Slots.chargeFold ys _ _ (fun v => twoBill u.2.2 v.2.2)
  intro v g w r
  simp only [client,send,join_eq u v (hu u h) (hv v g),extraWork,joinTo,twoBill,join_gates]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.insert_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.join_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.add_fold
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.pair_fold
