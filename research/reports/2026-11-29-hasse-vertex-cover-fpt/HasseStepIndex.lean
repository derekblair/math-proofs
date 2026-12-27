import HasseStepPause

/-! Pointwise semantics. A proposed observation can be checked against
the two adjacent iterates, even in the interior of a long word scan. -/
namespace HasseCounting.Stack.Replay

variable {K L A : Type} [DecidableEq K] {P : Program K L}
variable {pc : Option L} {v : Cells K} {t : Store K} {n : ℕ}

def asConfig (r : A × Option L × Cells K) : Config K L := cfg r.2.1 (store r.2.2)

private theorem single (P : Program K L) (f : Watch K L A)
    (r : A × Option L × Cells K) (live : r.2.1 ≠ none) :
    let u := scan P f 1 r.1 r.2.1 r.2.2
    Turing.TM2.step (fun x => compile (P x)) (asConfig r) = some (asConfig u) ∧
      u.1 = f r.1 (asConfig r) (asConfig u) := by
  obtain ⟨a, pc, cells⟩ := r
  cases pc with
  | none => exact (live rfl).elim
  | some i =>
    refine ⟨?_, rfl⟩
    change some (Turing.TM2.stepAux (compile (P i)) none (store cells)) = _
    rw [compile_exact, issue_eq] <;> rfl

theorem scan_step (tr : Trace P pc (store v) none t n) {k : ℕ} (lt : k < n)
    (f : Watch K L A) (a : A) :
    let r := scan P f k a pc v
    let u := scan P f (k+1) a pc v
    Turing.TM2.step (fun x => compile (P x)) (asConfig r) = some (asConfig u) ∧
      u.1 = f r.1 (asConfig r) (asConfig u) := by
  have live : (scan P f k a pc v).2.1 ≠ none := by
    intro dead
    have back := (scan_cut tr lt.le f a).2
    rw [dead] at back
    have zero := (trace_none back).2.2
    omega
  rw [Nat.add_comm k 1, scan_add P f 1 k]
  exact single P f _ live

/-- Two cuts of the same terminating run agree on control and every
stack only at the same index. Observer state is immaterial. -/
theorem scan_injective (tr : Trace P pc (store v) none t n) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) (f : Watch K L A) (a : A)
    (eq : asConfig (scan P f i a pc v) = asConfig (scan P f j a pc v)) : i = j := by
  have left := (scan_cut tr hi f a).2
  have right := (scan_cut tr hj f a).2
  have label : (scan P f i a pc v).2.1 = (scan P f j a pc v).2.1 :=
    congrArg (fun c => c.l) eq
  have mem : store (scan P f i a pc v).2.2 = store (scan P f j a pc v).2.2 :=
    congrArg (fun c => c.stk) eq
  rw [label, mem] at left
  have same := left.halt_length right
  omega

/-- Extra budget leaves the last observed transition and every
sparse cell intact. A shorter scan cannot have the same counter. -/
theorem scan_finished (tr : Trace P pc (store v) none t n) (k : ℕ)
    (f : Watch K L A) (a : A) :
    scan P f k a pc v = walk P f a pc v ⟨n, t, tr⟩ ↔ n ≤ k := by
  have stop := (walk_steps tr f a).1
  constructor
  · intro eq
    by_contra short
    have back := (scan_cut tr (Nat.le_of_lt (Nat.lt_of_not_ge short)) f a).2
    rw [eq, stop] at back
    have zero := (trace_none back).2.2
    omega
  · intro enough
    have split := scan_add P f (k-n) n a pc v
    rw [Nat.sub_add_cancel enough, ← walk_scan tr] at split
    have stay (r : A × Option L × Cells K) (dead : r.2.1 = none) (m : ℕ) :
        scan P f m r.1 r.2.1 r.2.2 = r := by
      obtain ⟨z, l, cells⟩ := r
      change l = none at dead
      subst l
      cases m <;> rfl
    exact split.trans (stay _ stop (k-n))

end HasseCounting.Stack.Replay
