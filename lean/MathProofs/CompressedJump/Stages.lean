import MathProofs.CompressedJump.Stage

/-! # Iterating compressed stages on the quotient inventory -/
namespace CompressedJump.Scheduler.Fast
open Batch Bulk
variable {α : Type*} [DecidableEq α] {s : Data α} {A B T U u v : List α}
    {x y z d : α} {f r : α → Int} {mode : Mode} {H : Int} {k n : Nat}

def payAll (r : α → Int) : Code α → α → Int
  | [] => r
  | (b,k) :: c => payAll (debitBase k r b) c

def exitAll (p : Option α) : Code α → Option α
  | [] => p
  | b :: c => exitAll (exitPred p b) c

theorem pay_eq (r : α → Int) (c : Code α) : payAll r c = spend r (decode c) := by
  induction c generalizing r with
  | nil => funext;simp [payAll,spend]
  | cons b c ih =>
    obtain ⟨b,k⟩ := b
    rw [payAll,ih,debitBase_eq,decode_cons,spend_append,spend_copies]

omit [DecidableEq α] in
theorem exitAll_eq (p : Option α) (c : Code α) : exitAll p c = last p (decode c) := by
  induction c generalizing p with
  | nil => rfl
  | cons b c ih => rw [exitAll,ih,exit_eq,decode_cons,last_append]

variable [PartialOrder α] [DecidableLE α] [DecidableLT α] (s : Data α) (types : List α)

def stages : Nat → Option α → (α → Int) → Code α
  | 0, _, _ => []
  | n+1, p, r =>
    let A := types.filter (active types r)
    let c := stage s types.length A p r
    c ++ stages n (exitAll p c) (payAll r c)

theorem stages_size (n : Nat) (p : Option α) (r : α → Int) :
    Narrow (2*types.length) (stages s types n p r) ∧
      (stages s types n p r).length ≤ (ticks types.length + 1)*n := by
  induction n generalizing p r with
  | zero => simp [stages,Narrow]
  | succ n ih =>
    obtain ⟨width,len⟩ := stage_size s (List.length_filter_le (active types r) types) p r
    rw [stages,List.length_append,Nat.mul_succ,Nat.add_comm (_*n)]
    exact ⟨narrow_append width (ih _ _).1,Nat.add_le_add len (ih _ _).2⟩

theorem stages_eq (ok : Correct s) (nd : types.Nodup) (all : ∀ a, a ∈ types)
    (n : Nat) (p : Option α) (w : List α) (size : w.dedup.length ≤ n)
    (cap : ∀ a, inventory w a ≤ s.L a) (run : Run s.key p (inventory w) w) :
    decode (stages s types n p (inventory w)) = w := by
  induction n generalizing p w with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero size)
    have : w = [] := by simpa using e
    simp [stages,this]
  | succ n ih =>
    by_cases emp : w = []
    · subst w
      have empty : types.filter (active types (inventory [])) = [] := by
        simp [List.filter_eq_nil_iff,active,inventory]
      rw [stages,empty]
      exact ih p [] (by simp) cap run
    obtain ⟨u,z,v,rfl,sub,out⟩ := first_final w emp
    have smaller := type_bound (List.subset_append_right u (z :: v))
    rw [List.dedup_cons_of_notMem out,List.length_cons] at smaller
    let r := inventory (u ++ z :: v)
    let A := types.filter (active types r)
    let c := stage s types.length A p r
    have act (a) : a ∈ A ↔ Active (inventory (z :: v)) a := by
      rw [List.mem_filter,active_correct types all,and_iff_right (all a)]
      exact active_prefix sub a
    have e : decode c = u ++ [z] :=
      stage_eq ok (List.length_filter_le ..) act (nd.filter _) sub out cap run
    have pay : payAll r c = inventory v := by
      rw [pay_eq,e,spend_append,left_over,debit]
    have split : u ++ z :: v = decode c ++ v := by rw [e,List.append_assoc];rfl
    have tail := ((run_append s.key p r (decode c) v).mp (by rw [← split];exact run)).2
    rw [← pay_eq,pay,← exitAll_eq] at tail
    have small (a) : inventory v a ≤ s.L a := by
      have := cap a
      simp only [inventory,List.count_append,List.count_cons] at this ⊢;omega
    rw [stages]
    change decode (c ++ stages s types n (exitAll p c) (payAll r c)) = _
    rw [decode_append,pay,ih _ _ (by omega) small tail,← split]

end CompressedJump.Scheduler.Fast
