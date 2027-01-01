import Init

/-!
Finite-control bit stack traces. A step may test empty stacks and read,
pop or push one bit per stack. Natural clock fields in the applications
are heights of unary stacks (only zero, successor and predecessor).
Trace lengths and storage functions belong to the proof, not the machine.
-/
namespace URMBitRun

variable {α : Type} {step : α → Option α} {s t u : α} {m n : Nat}

/-- A successful prefix of exactly n synchronous transitions. -/
inductive Run (step : α → Option α) : α → Nat → α → Prop where
  | nil (s : α) : Run step s 0 s
  | next {s t u : α} {n : Nat} : step s = some t → Run step t n u → Run step s (n+1) u

theorem Run.one (h : step s = some t) : Run step s 1 t := .next h (.nil _)

theorem Run.append (a : Run step s m t) (b : Run step t n u) :
    Run step s (m+n) u := by
  induction a with
  | nil => simpa using b
  | next h _ ih => rw [Nat.succ_add]; exact .next h (ih b)

/-- Any other successful run from this input is a prefix of a halting one. -/
theorem Run.split (a : Run step s m t) (stop : step t = none) (b : Run step s n u) :
    n ≤ m ∧ Run step u (m-n) t := by
  induction b generalizing m with
  | nil => exact ⟨Nat.zero_le _,a⟩
  | next e _ ih =>
    cases a with
    | nil => simp [stop] at e
    | next f rest =>
      cases Option.some.inj (e.symm.trans f)
      obtain ⟨le,r⟩ := ih rest
      exact ⟨Nat.succ_le_succ le, by simpa only [Nat.succ_sub_succ_eq_sub] using r⟩

theorem Run.growth (size : α → Nat)
    (cost : ∀ x y, step x = some y → size y ≤ size x + 1) (a : Run step s m t) :
    size t ≤ size s + m := by
  induction a with
  | nil => exact Nat.le_refl _
  | next e _ ih =>
    have := cost _ _ e
    omega

theorem Run.conserve (size : α → Nat)
    (cost : ∀ x y, step x = some y → size y ≤ size x) (a : Run step s m t) :
    size t ≤ size s := by
  induction a with
  | nil => exact Nat.le_refl _
  | next e _ ih => exact Nat.le_trans ih (cost _ _ e)

end URMBitRun

#print axioms URMBitRun.Run.one
#print axioms URMBitRun.Run.append
#print axioms URMBitRun.Run.split
#print axioms URMBitRun.Run.growth
#print axioms URMBitRun.Run.conserve
