import HasseStepFold

/-! Single pass to the first halt. A proof of termination licenses the
loop. The length chosen for the termination argument is erased. -/
namespace HasseCounting.Stack.Replay

variable {K L A : Type} [DecidableEq K] {P : Program K L}

abbrev Stops (P : Program K L) (pc : Option L) (v : Cells K) : Prop :=
  ∃ n, ∃ t, Trace P pc (store v) none t n

private theorem next_stops {i : L} {v : Cells K} (h : Stops P (some i) v) :
    Stops P (issue (P i) v).1 (issue (P i) v).2 := by
  obtain ⟨n, t, tr⟩ := h
  cases tr with
  | @step _ _ j u _ _ m e tail =>
    rw [issue_eq] at e
    refine ⟨m, t, ?_⟩
    rw [show (issue (P i) v).1 = j from congrArg Prod.fst e,
      show store (issue (P i) v).2 = u from congrArg Prod.snd e]
    exact tail

private theorem next_lt {i : L} {v : Cells K} (h : Stops P (some i) v)
    (q : Stops P (issue (P i) v).1 (issue (P i) v).2) :
    Classical.choose q < Classical.choose h := by
  obtain ⟨_, all⟩ := Classical.choose_spec h
  obtain ⟨_, tail⟩ := Classical.choose_spec q
  have same := all.halt_length (.step (issue_eq (P i) v) tail)
  rw [same]
  exact Nat.lt_succ_self _

/-- The only runtime stopping test is the program counter. There is
no extrapolation, fuel, repeated prefix or special case for a call. -/
def walk (P : Program K L) (f : Watch K L A) :
    A → (pc : Option L) → (v : Cells K) → Stops P pc v → A × Option L × Cells K
  | a, none, v, _ => (a, none, v)
  | a, some i, v, h =>
    let r := issue (P i) v
    walk P f (f a (cfg (some i) (store v)) (cfg r.1 (store r.2))) r.1 r.2 (next_stops h)
termination_by _ _ _ h => Classical.choose h
decreasing_by exact next_lt h (next_stops h)

theorem walk_scan {pc : Option L} {v : Cells K} {t : Store K} {n : ℕ}
    (tr : Trace P pc (store v) none t n) (f : Watch K L A) (a : A) :
    walk P f a pc v ⟨n, t, tr⟩ = scan P f n a pc v := by
  induction n generalizing pc v a with
  | zero =>
    cases tr
    rw [walk, scan]
  | succ n ih =>
    cases tr with
    | @step i _ j u _ _ _ e tail =>
      rw [issue_eq] at e
      have rest : Trace P (issue (P i) v).1 (store (issue (P i) v).2) none t n := by
        rw [show (issue (P i) v).1 = j from congrArg Prod.fst e,
          show store (issue (P i) v).2 = u from congrArg Prod.snd e]
        exact tail
      rw [walk, scan]
      apply ih (pc := (issue (P i) v).1) (v := (issue (P i) v).2)
      exact rest

/-- The result includes the entire final store. Equality of the
accumulators holds for every observer, including order-sensitive ones. -/
theorem walk_steps {pc : Option L} {v : Cells K} {t : Store K} {n : ℕ}
    (tr : Trace P pc (store v) none t n) (f : Watch K L A) (a : A) :
    let r := walk P f a pc v ⟨n, t, tr⟩
    r.2.1 = none ∧ store r.2.2 = t ∧
      (pulse P f)^[n] (a, some (cfg pc (store v))) = (r.1, some (cfg none t)) := by
  rw [walk_scan tr]
  exact scan_steps tr f a v rfl

end HasseCounting.Stack.Replay
