import HasseStackReplay

/-! Measure a compiled flow from its input stacks, without relying
on a particular controller continuation. Put a halt at a fresh label
and discount just that one instruction. -/
namespace HasseCounting.Stack

theorem Trace.halt_length {K L : Type} [DecidableEq K] {P : Program K L}
    {i : Option L} {s t u : Store K} {a b : ℕ}
    (left : Trace P i s none t a) (right : Trace P i s none u b) : a = b := by
  induction a generalizing i s b with
  | zero =>
    cases left
    cases right
    rfl
  | succ a ih =>
    cases left with
    | step e tail =>
      cases right with
      | step f rest =>
        rw [e] at f
        cases f
        exact congrArg Nat.succ (ih tail rest)

namespace Replay

variable {K L : Type} [DecidableEq K]

/-- The sparse representation of the final store need not be unique. -/
theorem halt_boundary {P : Program K L} {pc : Option L} {cells : Cells K}
    {u : Store K} {n : ℕ} (halt : Trace P pc (store cells) none u n) (fuel : ℕ) :
    (n ≤ fuel → ∃ v, store v = u ∧ run P fuel pc cells = (fuel-n, none, v)) ∧
    (¬ n ≤ fuel → (run P fuel pc cells).2.1 ≠ none) := by
  constructor
  · intro enough
    obtain ⟨v, s, eq⟩ := follow halt cells rfl (fuel-n)
    rw [Nat.sub_add_cancel enough, run_none] at eq
    exact ⟨v, s, eq⟩
  · intro short stop
    have tr := (run_trace P fuel pc cells).2
    rw [stop] at tr
    have eq := tr.halt_length halt
    omega

def standalone (p : Flow K) : Program K (Option p.Lbl)
  | none => .halt
  | some i => p.code some none i

/-- The budget supplied by the caller is for the flow itself. Even
a zero-step flow must take the extra halt. Return the entire store. -/
def flowTrial (p : Flow K) (v : Cells K) (fuel : ℕ) : Option (ℕ × Store K) :=
  let r := run (standalone p) (fuel+1) (some (p.entry some none)) v
  if r.2.1.isNone then some (fuel-r.1, store r.2.2) else none

theorem flowTrial_cutoff {p : Flow K} {s t : Store K} {n : ℕ} {v : Cells K}
    (steps : Runs p s t n) (start : store v = s) (fuel : ℕ) :
    flowTrial p v fuel = if n ≤ fuel then some (n, t) else none := by
  have place : Placed (standalone p) p some none := fun _ => rfl
  have stop : Trace (standalone p) (some none) t none t 1 := .step rfl .refl
  have halt := (steps.trace place).append stop
  rw [← start, Nat.add_comm 1 n] at halt
  have boundary := halt_boundary halt (fuel+1)
  unfold flowTrial
  by_cases enough : n ≤ fuel
  · obtain ⟨w, same, eq⟩ := boundary.1 (by omega)
    rw [eq, ite_eq_left enough]
    change some (fuel-(fuel+1-(n+1)), store w) = some (n, t)
    rw [same, show fuel-(fuel+1-(n+1)) = n by omega]
  · have live := boundary.2 (by omega)
    have miss : ¬ (run (standalone p) (fuel+1) (some (p.entry some none)) v).2.1.isNone = true := by
      cases h : (run (standalone p) (fuel+1) (some (p.entry some none)) v).2.1 with
      | none => exact (live h).elim
      | some i => exact Bool.false_ne_true
    rw [ite_eq_right enough]
    exact ite_eq_right miss

end Replay
end HasseCounting.Stack
