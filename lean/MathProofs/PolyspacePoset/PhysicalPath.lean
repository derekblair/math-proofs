import MathProofs.PolyspacePoset.Physical

/-! A trace records every intermediate space bound and every input
to the producer. Time is an upper bound. The indices are proofs,
not counters inspected by the interpreter. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

structure Supply where
  issue : Strip → Script
  valid : Strip → Prop

def Allowed (f : Supply) (s : Heads) :=
  match port s with
  | none => True
  | some q => f.valid q

inductive Path (f : Supply) (room : ℕ) : ℕ → Heads → Heads → Prop
  | done {s : Heads} {t : ℕ} (size : slots s ≤ room) : Path f room t s s
  | next {s r : Heads} {t : ℕ} (size : slots s ≤ room) (ok : Allowed f s)
      (rest : Path f room t (move f.issue s) r) : Path f room (t+1) s r

variable {f : Supply} {a b t u w : ℕ} {x y z : Heads}

theorem Path.start (h : Path f w t x y) : slots x ≤ w := by cases h <;> assumption

theorem Path.more (h : Path f w t x y) (l : t ≤ u) : Path f w u x y := by
  induction h generalizing u with
  | done s => exact .done s
  | next s p _ ih =>
    cases u with
    | zero => omega
    | succ u => exact .next s p (ih (Nat.le_of_succ_le_succ l))

theorem Path.trans (g : Path f w t x y) (h : Path f w u y z) : Path f w (t+u) x z := by
  induction g with
  | done => exact h.more (Nat.le_add_left ..)
  | next s p _ ih =>
    rw [Nat.succ_add]
    exact .next s p (ih h)

theorem Path.before (h : Path f w t y z) (g : slots x ≤ w)
    (p : port x = none) (e : move f.issue x = y) : Path f w (t+1) x z :=
  .next g (by simp only [Allowed,p]) (e.symm ▸ h)

theorem unit_step (g : slots x ≤ w) (p : port x = none) (e : move f.issue x = y)
    (k : slots y ≤ w) : Path f w 1 x y :=
  Path.before (.done k) g p e

theorem Path.iterate (h : Path f w t x y) :
    ∃ i ≤ t, (move f.issue)^[i] x = y ∧
      (∀ j ≤ i, bitsUsed ((move f.issue)^[j] x) ≤ 4*w+2) ∧
      ∀ j < i, Allowed f ((move f.issue)^[j] x) := by
  induction h with
  | done g =>
    refine ⟨0,Nat.zero_le _,rfl,?_,by intro j hj; omega⟩
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj,Function.iterate_zero_apply]
    exact (bits_used _).trans (by omega)
  | next g p _ ih =>
    obtain ⟨i,hi,r,s,a⟩ := ih
    refine ⟨i+1,by omega,by rw [Function.iterate_succ_apply,r],?_,?_⟩
    · rintro (_|j) hj
      · rw [Function.iterate_zero_apply]
        exact (bits_used _).trans (by omega)
      rw [Function.iterate_succ_apply]
      exact s j (by omega)
    · rintro (_|j) hj
      · exact p
      rw [Function.iterate_succ_apply]
      exact a j (by omega)

theorem ready_slots (c : Script) (d : Strip) : slots (ready c d) = c.length+d.length := rfl

theorem active_slots (c : Script) (l r : Strip) (b : Bool) :
    slots (active c l r b) = c.length+l.length+r.length := rfl

theorem ignoring_slots (c : Script) (l r : Strip) :
    slots (ignoring c l r) = c.length+l.length+r.length := rfl

theorem feeding_slots (c w : Script) (d : Strip) :
    slots (feeding c w d) = c.length+w.length+d.length := rfl

end PolyspacePoset.Store.Physical
