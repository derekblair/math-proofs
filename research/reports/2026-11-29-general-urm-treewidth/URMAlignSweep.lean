import URMAlignClient

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
open Linker.Producer
open Stream.Returns (Head)
variable {b : ℕ} {α : Type} (m : ℕ) (c : Sink α)

def expected : Tree b → α → α
  | .empty, z => z
  | .add i t, z => (keys m t).foldr (addTo c i.val) (expected t z)
  | .drop _ t, z => expected t z
  | .edge _ _ _ _ _ t, z => expected t z
  | .join l r, z =>
    (keys m l).foldr (fun u y => (keys m r).foldr (joinTo c u) y)
      (expected r (expected l z))

def filterFee : Tree b → ℕ
  | .add _ t => oneSum (keys m t)
  | .join l r => pairSum (keys m l) (keys m r)
  | _ => 0

theorem visit_eq (t : Tree b) (z : α) (p : ℕ) :
    Slots.reference m (client b c) t (z,p) = (expected m c t z,p+total (filterFee m) t) := by
  induction t generalizing z p with
  | empty => rfl
  | drop _ t ih | edge _ _ _ _ _ t ih =>
    simp only [Slots.reference,expected,total,filterFee,add_zero,ih]
  | add i t ih =>
    rw [Slots.reference,ih,add_fold c i.val _ (rows_good m t)]
    simp only [expected,total,filterFee,add_assoc]
  | join l r il ir =>
    rw [Slots.reference,il,ir,pair_fold c _ _ (rows_good m l) (rows_good m r)]
    simp only [expected,total,filterFee,add_assoc]

theorem split_sum {β : Type} (xs : List β) (a b : β → ℕ) :
    (xs.map (fun x => a x + b x)).sum = (xs.map a).sum + (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem split_local (a : Head) (t : Tree b) :
    scheduled a m t = Slots.nodeFee a m t + filterFee m t := by
  cases t with
  | empty | drop | edge => rfl
  | add i t =>
    simp only [scheduled,Slots.nodeFee,filterFee,singleCost,Slots.oneFee,oneSum,
      split_sum (keys m t) (setup a) (fun u => oneBill u.2.2)]
    omega
  | join l r =>
    have inner (u : State b) : testSum a u (keys m r) =
        Slots.innerFee a (keys m r) u + rowSum (keys m r) u :=
      split_sum _ (pairSetup a u) (fun v => twoBill u.2.2 v.2.2)
    simp only [scheduled,Slots.nodeFee,filterFee,pairCost,Slots.twoFee,pairSum,inner,
      split_sum (keys m l) (Slots.innerFee a (keys m r)) (rowSum (keys m r))]
    omega

theorem split_total (a : Head) (t : Tree b) :
    total (scheduled a m) t = total (Slots.nodeFee a m) t + total (filterFee m) t := by
  rw [show scheduled a m = fun y => Slots.nodeFee a m y + filterFee m y from
    funext (split_local m a),Sequential.Serial.Memory.Frame.total_add]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.visit_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.split_sum
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.split_local
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.split_total
