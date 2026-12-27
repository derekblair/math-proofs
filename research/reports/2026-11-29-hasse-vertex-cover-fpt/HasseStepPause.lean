import HasseStepWalk

/-! Splitting the single-step loop at an arbitrary instruction preserves
the accumulated observations and even the order of the sparse cells. -/
namespace HasseCounting.Stack.Replay

variable {K L A : Type} [DecidableEq K] {P : Program K L}

theorem scan_add (P : Program K L) (f : Watch K L A) (m n : ℕ)
    (a : A) (pc : Option L) (v : Cells K) :
    scan P f (m+n) a pc v =
      let r := scan P f n a pc v
      scan P f m r.1 r.2.1 r.2.2 := by
  induction n generalizing a pc v with
  | zero => rfl
  | succ n ih =>
    cases pc with
    | none => cases m <;> rfl
    | some i => exact ih _ _ _

variable {pc : Option L} {v : Cells K} {t : Store K} {n k : ℕ}

theorem scan_cut (tr : Trace P pc (store v) none t n) (le : k ≤ n)
    (f : Watch K L A) (a : A) :
    let r := scan P f k a pc v
    Trace P pc (store v) r.2.1 (store r.2.2) k ∧
      Trace P r.2.1 (store r.2.2) none t (n-k) := by
  induction k generalizing pc v n a with
  | zero => exact ⟨.refl, tr⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases tr with
      | @step i _ j u _ _ _ e tail =>
        rw [issue_eq] at e
        let r := issue (P i) v
        have rest : Trace P r.1 (store r.2) none t n := by
          rw [show r.1 = j from congrArg Prod.fst e, show store r.2 = u from congrArg Prod.snd e]
          exact tail
        have sub := ih (pc := r.1) (v := r.2) (n := n) (a := f a (cfg (some i) (store v))
          (cfg r.1 (store r.2))) rest (Nat.le_of_succ_le_succ le)
        rw [Nat.succ_sub_succ_eq_sub]
        exact ⟨.step (issue_eq (P i) v) sub.1, sub.2⟩

/-- At the last step, resumption is a no-op. At any earlier step the
same sparse state can be passed directly to the unbounded loop. -/
theorem walk_pause (tr : Trace P pc (store v) none t n) (le : k ≤ n)
    (f : Watch K L A) (a : A) :
    let r := scan P f k a pc v
    ∃ h : Stops P r.2.1 r.2.2,
      walk P f a pc v ⟨n, t, tr⟩ = walk P f r.1 r.2.1 r.2.2 h := by
  have rest := (scan_cut tr le f a).2
  refine ⟨⟨n-k, t, rest⟩, ?_⟩
  rw [walk_scan tr, walk_scan rest]
  have split := scan_add P f (n-k) k a pc v
  rw [Nat.sub_add_cancel le] at split
  exact split

end HasseCounting.Stack.Replay
