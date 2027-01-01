import URMFeedPair
import URMEmitTree
import URMTableChildPrice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed
open URMTreewidth Linker Linker.Producer
variable {b : ℕ}

/-- Reserve the bound for each occurrence independently of the
unread suffix and the stale cells of the two table stacks. -/
def reserve (xs ys : List (State b)) :=
  (xs.map fun x => (ys.map (budget x)).sum).sum

def localWork (m : ℕ) : Tree b → ℕ
  | .join l r => reserve (keys m l) (keys m r)
  | _ => 0

theorem sum_factor (xs : List (State b)) (p q : State b → ℕ)
    (h : ∀ x ∈ xs, p x ≤ 5*q x) :
    (xs.map p).sum ≤ 5*(xs.map q).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

theorem local_le (pos : 0 < b) (m : ℕ) (z : Tree b) :
    localWork m z ≤ 5*Emit.localWork m z := by
  cases z with
  | empty | add | drop | edge => exact Nat.zero_le _
  | join l r =>
    simp only [localWork,Emit.localWork,reserve,Emit.pairSum]
    apply sum_factor
    intro u hu
    apply sum_factor
    intro v hv
    have hi := budget_le u v (rows_good m l u hu) (rows_good m r v hv)
    have lo := (child_reply u v).2
    omega

theorem tree_le (pos : 0 < b) (m : ℕ) (z : Tree b) :
    total (localWork m) z ≤ 5*total (Emit.localWork m) z := by
  have h := TableTape.Child.total_le (localWork m) (fun y => Emit.localWork m y * 5)
    (fun y => by rw [mul_comm]; exact local_le pos m y) z
  rw [TableTape.Child.total_mul,mul_comm] at h
  exact h

def cap (b : ℕ) := states b*(states b*(318*b+83))

theorem local_cap (m : ℕ) (z : Tree b) : localWork m z ≤ cap b := by
  cases z with
  | empty | add | drop | edge => exact Nat.zero_le _
  | join l r =>
    calc
      _ ≤ ((keys m l).map fun _ => ((keys m r).map fun _ => 318*b+83).sum).sum := by
        simp only [localWork,reserve]
        apply List.sum_le_sum
        intro u hu
        apply List.sum_le_sum
        intro v hv
        exact budget_le u v (rows_good m l u hu) (rows_good m r v hv)
      _ = (keys m l).length*((keys m r).length*(318*b+83)) := by simp
      _ ≤ cap b := Nat.mul_le_mul (rows_length m l)
        (Nat.mul_le_mul_right (318*b+83) (rows_length m r))

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem named_bound (_valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    let xs := Allocation.namedInput B td a Q D
    let u := decoded t td.nodeCount (Nat.log 2 (Fintype.card V)) xs
    total (localWork td.introEdges.card) u ≤ 5*total (Emit.localWork td.introEdges.card) u :=
  tree_le (Nat.succ_pos t) td.introEdges.card _

theorem named_cap (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    let xs := Allocation.namedInput B td a Q D
    let u := decoded t td.nodeCount (Nat.log 2 (Fintype.card V)) xs
    total (localWork td.introEdges.card) u ≤ td.nodeCount * cap (t+1) := by
  intro xs u
  have h := total_bound _ _ (local_cap td.introEdges.card) u
  unfold u xs at h
  rw [decoded_nodes valid B a Q D] at h
  exact h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.sum_factor
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.local_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.tree_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.local_cap
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.named_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.named_cap
