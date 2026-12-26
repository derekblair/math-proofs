import URMRoutingLayout

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits
open Routing
/-- Fixed-width fields need only an injective writer. In particular
the empty vertex type needs no decoder from arbitrary bit strings. -/
structure BitField (α : Type) (d : ℕ) where
  bits : α → Bus d
  inj : Function.Injective bits

variable {α β : Type} {d e : ℕ}

def BitField.pair (p : BitField α d) (q : BitField β e) : BitField (α × β) (d+e) where
  bits x := concatenate (p.bits x.1) (q.bits x.2)
  inj := by
    intro x y h
    change concatenate (p.bits x.1) (q.bits x.2) = concatenate (p.bits y.1) (q.bits y.2) at h
    apply Prod.ext
    · apply p.inj
      simpa only [front_concat] using congrArg (front d e) h
    · apply q.inj
      simpa only [back_concat] using congrArg (back d e) h

def BitField.vector (p : BitField α d) (k : ℕ) : BitField (Fin k → α) (spanBits d k) where
  bits x := ((raw d).vector k).write (fun i => p.bits (x i))
  inj := by
    intro x y h
    let v := (raw d).vector k
    have eq : (fun i => p.bits (x i)) = (fun i => p.bits (y i)) :=
      (v.recover (fun i => p.bits (x i))).symm.trans
        ((congrArg v.parse h).trans (v.recover (fun i => p.bits (y i))))
    exact funext fun i => p.inj (congrFun eq i)

def BitField.via (p : BitField α d) (f : β → α) (h : Function.Injective f) : BitField β d :=
  ⟨p.bits ∘ f,p.inj.comp h⟩

def flag : BitField Bool 1 :=
  ⟨fun x _ => x,fun _ _ h => congrFun h 0⟩

def small (w k : ℕ) (h : k ≤ 2^w) : BitField (Fin k) w where
  bits x := digits w x.val
  inj := by
    intro x y eq
    change digits w x.val = digits w y.val at eq
    have same := congrArg (number w) eq
    rw [number_digits _ _ (x.isLt.trans_le h),number_digits _ _ (y.isLt.trans_le h)] at same
    exact Fin.ext same

theorem small_value (w k : ℕ) (h : k ≤ 2^w) (x : Fin k) :
    number w ((small w k h).bits x) = x.val :=
  number_digits w _ (x.isLt.trans_le h)

def fieldWidth (b n m : ℕ) := Nat.log 2 (max (7*b+1) (b+n+m+1)) + 1

theorem field_capacity (b n m : ℕ) : b+n+m+1 ≤ 2^fieldWidth b n m :=
  (le_max_right (7*b+1) (b+n+m+1)).trans
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le

def vertexField (b n m : ℕ) : BitField (Vertex b n) (fieldWidth b n m) :=
  let f : Vertex b n ≃ Fin (b+n) := finSumFinEquiv
  (small (fieldWidth b n m) (b+n) ((show b+n ≤ b+n+m+1 by omega).trans
    (field_capacity b n m))).via f f.injective

def rankField (b n m : ℕ) :
    BitField (Token b m → Fin (Fintype.card (Token b m) + 1)) (spanBits (fieldWidth b n m) (b+m)) :=
  let a := small (fieldWidth b n m) (Fintype.card (Token b m) + 1) (by
    rw [Token,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    exact (show b+m+1 ≤ b+n+m+1 by omega).trans (field_capacity b n m))
  let f : Token b m ≃ Fin (b+m) := finSumFinEquiv
  (a.vector (b+m)).via (fun r : Token b m → Fin (Fintype.card (Token b m) + 1) =>
      fun i => r (f.symm i)) (by
    intro x y eq
    funext i
    simpa only [Equiv.symm_apply_apply] using congrFun eq (f i))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.small_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.field_capacity
