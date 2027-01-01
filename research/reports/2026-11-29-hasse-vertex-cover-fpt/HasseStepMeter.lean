import HasseStepPause

/-! Count actual invocations of the observer. The counter can also
index a sample, e.g. to retain both endpoints of just one step. -/
namespace HasseCounting.Stack.Replay

variable {K L A : Type} [DecidableEq K] {P : Program K L}

def meter (f : Watch K L A) : Watch K L (ℕ × A) :=
  fun a c d => (a.1 + 1, f a.2 c d)

theorem scan_meter {i j : Option L} {s t : Store K} {n : ℕ}
    (tr : Trace P i s j t n) (f : Watch K L A) (a : A) (b : ℕ)
    (v : Cells K) (hv : store v = s) :
    scan P (meter f) n (b, a) i v =
      let r := scan P f n a i v
      ((b+n, r.1), r.2) := by
  induction tr generalizing a b v with
  | refl => rfl
  | @step i s j t l u n e tail ih =>
    rw [← hv, issue_eq] at e
    have pc : (issue (P i) v).1 = j := congrArg Prod.fst e
    have mem : store (issue (P i) v).2 = t := congrArg Prod.snd e
    simp only [scan, pc, mem, hv, meter]
    rw [show b+(n+1) = b+1+n by omega]
    exact ih _ (b+1) _ mem

theorem walk_meter {pc : Option L} {v : Cells K} {t : Store K} {n : ℕ}
    (tr : Trace P pc (store v) none t n) (f : Watch K L A) (a : A) :
    walk P (meter f) (0, a) pc v ⟨n, t, tr⟩ =
      let r := walk P f a pc v ⟨n, t, tr⟩
      ((n, r.1), r.2) := by
  rw [walk_scan tr, walk_scan tr]
  simpa only [Nat.zero_add] using scan_meter tr f a 0 v rfl

/-- The observer is called exactly n times. The compiled program
advances in lockstep and agrees also on the final private stacks. -/
theorem metered_steps {pc : Option L} {v : Cells K} {t : Store K} {n : ℕ}
    (tr : Trace P pc (store v) none t n) (f : Watch K L A) (a : A) :
    let r := walk P (meter f) (0, a) pc v ⟨n, t, tr⟩
    r.1.1 = n ∧ r.2.1 = none ∧ store r.2.2 = t ∧
      (pulse P f)^[n] (a, some (cfg pc (store v))) = (r.1.2, some (cfg none t)) := by
  rw [walk_meter tr]
  exact ⟨rfl, walk_steps tr f a⟩

end HasseCounting.Stack.Replay
