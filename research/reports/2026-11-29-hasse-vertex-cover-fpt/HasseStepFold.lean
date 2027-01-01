import HasseFlowReplay

/-! Fold an arbitrary observer over adjacent configurations. Keep the
sparse cells for resumption. No list of configurations is allocated. -/
namespace HasseCounting.Stack.Replay

variable {K L A : Type} [DecidableEq K]

abbrev Watch (K L A : Type) := A → Config K L → Config K L → A

/-- The reference observer sees exactly the successful TM2 steps,
including the transition whose destination has no control label. -/
def pulse (P : Program K L) (f : Watch K L A) :
    A × Option (Config K L) → A × Option (Config K L)
  | (a, none) => (a, none)
  | (a, some c) =>
    match Turing.TM2.step (fun r => compile (P r)) c with
    | none => (a, none)
    | some d => (f a c d, some d)

/-- A bounded observation can stop inside a call and resume there. -/
def scan (P : Program K L) (f : Watch K L A) :
    ℕ → A → Option L → Cells K → A × Option L × Cells K
  | 0, a, l, v => (a, l, v)
  | _+1, a, none, v => (a, none, v)
  | n+1, a, some i, v =>
    let r := issue (P i) v
    scan P f n (f a (cfg (some i) (store v)) (cfg r.1 (store r.2))) r.1 r.2

theorem scan_steps {P : Program K L} {i j : Option L} {s t : Store K} {n : ℕ}
    (tr : Trace P i s j t n) (f : Watch K L A) (a : A) (v : Cells K) (hv : store v = s) :
    let r := scan P f n a i v
    r.2.1 = j ∧ store r.2.2 = t ∧
      (pulse P f)^[n] (a, some (cfg i s)) = (r.1, some (cfg j t)) := by
  induction tr generalizing a v with
  | refl => exact ⟨rfl, hv, rfl⟩
  | @step i s j t l u n e tail ih =>
    have one : Turing.TM2.step (fun x => compile (P x)) (cfg (some i) s) =
        some (cfg j t) := by
      change some (Turing.TM2.stepAux (compile (P i)) none s) = _
      rw [compile_exact, e]
    rw [← hv, issue_eq] at e
    have pc : (issue (P i) v).1 = j := congrArg Prod.fst e
    have mem : store (issue (P i) v).2 = t := congrArg Prod.snd e
    simp only [scan, pc, mem, hv, Function.iterate_succ_apply, pulse, one]
    exact ih _ _ mem

end HasseCounting.Stack.Replay
