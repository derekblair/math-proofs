import URMEmitSpool
import URMForestProducer

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit

open Linker Linker.Producer
variable {b : ℕ}

def pairWork (x y : State b) := (child x.2.2 y.2.2).2.work

/-- Charge each occurrence in the two scans, even when the
compatibility test rejects all proposals of that pair. -/
def pairSum (xs ys : List (State b)) :=
  (xs.map fun x => (ys.map (pairWork x)).sum).sum

theorem batch_bound {α : Type} (xs : List (State b)) (cost : State b → ℕ)
    (step : State b → Tally (BranchGroup b α))
    (ok : ∀ x, cost x ≤ 34*(step x).gates) :
    (xs.map cost).sum ≤ 34*(batches xs step).gates := by
  induction xs with
  | nil => simp [batches]
  | cons x xs ih =>
    simp only [batches,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    exact Nat.add_le_add (ok x) ih

theorem store_bound (w n m : ℕ) (xs ys : List (State b)) :
    pairSum xs ys ≤ 34*(TableTape.readStore (TableTape.packed xs) fun x =>
      TableTape.readStore (TableTape.packed ys) (joinBatch w n m x)).gates := by
  rw [TableTape.readStore_pair]
  simp only [TableTape.extra,pairSum]
  apply batch_bound
  intro x
  apply batch_bound
  intro y
  have h := (child_bound x.2.2 y.2.2).2
  rw [joinBatch_eq]
  change (child x.2.2 y.2.2).2.work ≤ 34*Forest.joinPrice x y
  unfold Forest.joinPrice
  omega

theorem sum_cap (xs : List (State b)) (f : State b → ℕ) (d : ℕ)
    (h : ∀ x, f x ≤ d) : (xs.map f).sum ≤ xs.length*d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have one := h x
    omega

def localWork (m : ℕ) : Tree b → ℕ
  | .join l r => pairSum (keys m l) (keys m r)
  | _ => 0

def layerWork (b : ℕ) := states b * (states b * (168*b+12))

theorem local_cap (m : ℕ) (t : Tree b) : localWork m t ≤ layerWork b := by
  cases t with
  | empty | add | drop | edge => exact Nat.zero_le _
  | join l r =>
    refine (sum_cap (keys m l) (fun x => ((keys m r).map (pairWork x)).sum)
      (states b*(168*b+12)) ?_).trans (Nat.mul_le_mul_right _ (rows_length m l))
    intro x
    exact (sum_cap (keys m r) (pairWork x) (168*b+12)
      (fun y => (child_bound x.2.2 y.2.2).1)).trans (Nat.mul_le_mul_right _ (rows_length m r))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.batch_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.store_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.sum_cap
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.local_cap
