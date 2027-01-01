import HasseReplayCutoff

/-! Reflect the Mathlib step count back to the stack program. This
direction is needed to rule out earlier TM2 output, even when a different
word is proposed. The halt configuration has no successor. -/
namespace HasseCounting.Stack
open Turing StateTransition

variable {K L : Type} [DecidableEq K]

/-- Converse of Trace.steps for compiled configurations. Each instruction
restores the auxiliary register to none, even after a pop. -/
theorem Trace.of_steps {p : Program K L} {i j : Option L} {s t : Store K} {n : ℕ}
    (steps : (flip bind (TM2.step (fun r => compile (p r))))^[n] (some (cfg i s)) =
      some (cfg j t)) :
    Trace p i s j t n := by
  induction n generalizing i s with
  | zero =>
    change some (cfg i s) = some (cfg j t) at steps
    have same := Option.some.inj steps
    have lbl : i = j := congrArg (fun c : Config K L => c.l) same
    have mem : s = t := congrArg (fun c : Config K L => c.stk) same
    subst j
    subst t
    exact .refl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at steps
    cases i with
    | none =>
      have dead (m : ℕ) :
          (flip bind (TM2.step (fun r => compile (p r))))^[m] (none : Option (Config K L)) =
            none := by
        induction m with
        | zero => rfl
        | succ m hm =>
          rw [Function.iterate_succ_apply]
          exact hm
      change (flip bind (TM2.step (fun r => compile (p r))))^[n]
        (none : Option (Config K L)) = some (cfg j t) at steps
      rw [dead] at steps
      contradiction
    | some x =>
      change (flip bind (TM2.step (fun r => compile (p r))))^[n]
        (some (TM2.stepAux (compile (p x)) none s)) = some (cfg j t) at steps
      rw [compile_exact] at steps
      exact .step (j := (execute (p x) s).1) (t := (execute (p x) s).2) rfl (ih steps)

/-- Exact correspondence at *every* budget, including budgets shorter
than the complete run. No reachability hypothesis on the input. -/
theorem Replay.machine_iff [Fintype K] [Fintype L] (e : L) (p : Body K L)
    (input output : List Bool) (fuel : ℕ) :
    Nonempty (TM2OutputsInTime (device e p).tm input (some output) fuel) ↔
      Replay.accepts (Replay.run (framed e p) fuel (some .header)
        (Replay.initial K input)) output = true := by
  rw [Replay.replay_iff]
  constructor
  · rintro ⟨⟨⟨steps, run⟩, bound⟩⟩
    change steps ≤ fuel at bound
    erw [Option.map_some, init_eq e p, halt_eq e p] at run
    refine ⟨steps, bound, ?_⟩
    apply Trace.of_steps
    exact run
  · rintro ⟨_, bound, tr⟩
    exact Trace.outputs tr bound

end HasseCounting.Stack
