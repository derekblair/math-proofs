import HasseFramedTime

/-! Executable replay with a sparse store. Every write is recorded,
including writes to a stack the caller did not expect the code to use.
There is no stack whitelist or extra fuel for observing a halt. -/
namespace HasseCounting.Stack.Replay

abbrev Cells (K : Type) := List (K × List Bool)

variable {K L : Type} [DecidableEq K]

def store : Cells K → K → List Bool
  | [], _ => []
  | (j,v) :: s, i => if i = j then v else store s i

def write (k : K) (v : List Bool) : Cells K → Cells K
  | [] => [(k,v)]
  | (j,w) :: s => if j = k then (k,v) :: s else (j,w) :: write k v s

theorem store_write (k : K) (v : List Bool) (s : Cells K) :
    store (write k v s) = Function.update (store s) k v := by
  induction s with
  | nil =>
    funext i
    simp [write, store, Function.update_apply]
  | cons p s ih =>
    obtain ⟨j,w⟩ := p
    funext i
    by_cases he : j = k
    · subst j
      rw [write, ite_eq_left rfl, store]
      by_cases h : i = k
      · subst i
        rw [ite_eq_left rfl, Function.update_self]
      · rw [ite_eq_right h, Function.update_of_ne h, store, ite_eq_right h]
    · rw [write, ite_eq_right he, store, ih]
      by_cases h : i = j
      · subst i
        rw [ite_eq_left rfl, Function.update_of_ne he, store, ite_eq_left rfl]
      · rw [ite_eq_right h, Function.update_apply, Function.update_apply, store, ite_eq_right h]

/-- Evaluate the finite tree at a single control label. -/
def issue : Code K L → Cells K → Option L × Cells K
  | .jump l, s => (some l,s)
  | .halt, s => (none,s)
  | .put k b q, s => issue q (write k (b :: store s k) s)
  | .take k f, s => issue (f (store s k).head?) (write k (store s k).tail s)

theorem issue_eq (c : Code K L) (s : Cells K) :
    execute c (store s) = ((issue c s).1, store (issue c s).2) := by
  induction c generalizing s with
  | jump => rfl
  | halt => rfl
  | put k b q ih =>
    rw [execute, ← store_write]
    exact ih _
  | take k f ih =>
    rw [execute, ← store_write]
    exact ih _ _

/-- Return unused fuel, the next label (none at halt) and all stacks.
Each recursive call pays for exactly one label, including a halt. -/
def run (p : Program K L) : ℕ → Option L → Cells K → ℕ × Option L × Cells K
  | 0, l, s => (0,l,s)
  | n+1, none, s => (n+1,none,s)
  | n+1, some i, s =>
    let next := issue (p i) s
    run p n next.1 next.2

theorem run_none (p : Program K L) (n : ℕ) (s : Cells K) :
    run p n none s = (n,none,s) := by cases n <;> rfl

theorem run_trace (p : Program K L) (n : ℕ) (l : Option L) (s : Cells K) :
    (run p n l s).1 ≤ n ∧
    Trace p l (store s) (run p n l s).2.1 (store (run p n l s).2.2)
      (n - (run p n l s).1) := by
  induction n generalizing l s with
  | zero => exact ⟨le_rfl, .refl⟩
  | succ n ih =>
    cases l with
    | none =>
      rw [run_none]
      change n+1 ≤ n+1 ∧ Trace p none (store s) none (store s) (n+1-(n+1))
      rw [Nat.sub_self]
      exact ⟨le_rfl, .refl⟩
    | some i =>
      have sub := ih (issue (p i) s).1 (issue (p i) s).2
      simp only [run]
      refine ⟨sub.1.trans (Nat.le_succ _), ?_⟩
      rw [Nat.succ_sub sub.1]
      exact .step (issue_eq (p i) s) sub.2

/-- A specified trace consumes its exact length from any sufficient
fuel supply. No uniqueness or normal form of the list store is needed. -/
theorem follow {p : Program K L} {l j : Option L} {t u : Store K} {m : ℕ}
    (tr : Trace p l t j u m) (s : Cells K) (hs : store s = t) (extra : ℕ) :
    ∃ v, store v = u ∧ run p (extra+m) l s = run p extra j v := by
  induction tr generalizing s with
  | refl => exact ⟨s, hs, rfl⟩
  | @step i t j u last finish m e _ ih =>
    rw [← hs, issue_eq] at e
    have label : (issue (p i) s).1 = j := congrArg Prod.fst e
    have fileEq : store (issue (p i) s).2 = u := congrArg Prod.snd e
    obtain ⟨v,hv,eq⟩ := ih _ fileEq
    refine ⟨v,hv,?_⟩
    change run p (extra+m) (issue (p i) s).1 (issue (p i) s).2 = run p extra last v
    rw [label]
    exact eq

def initial (K : Type) (input : List Bool) : Cells (Port K) := [(.source,input)]

theorem initial_eq (input : List Bool) :
    store (initial K input) = slots input [] [] [] := by
  funext i
  cases i <;> rfl

variable [Fintype K]

/-- Check the full halted store, including unused and scratch stacks. -/
def accepts (r : ℕ × Option L × Cells (Port K)) (output : List Bool) : Bool :=
  r.2.1.isNone && decide (∀ i, store r.2.2 i = slots [] [] [] output i)

theorem accepts_iff (r : ℕ × Option L × Cells (Port K)) (output : List Bool) :
    accepts r output = true ↔ r.2.1 = none ∧ store r.2.2 = slots [] [] [] output := by
  simp [accepts, funext_iff]

theorem replay_iff (p : Program (Port K) (Label L)) (input output : List Bool) (fuel : ℕ) :
    accepts (run p fuel (some .header) (initial K input)) output = true ↔
      ∃ m ≤ fuel, Trace p (some .header) (slots input [] [] []) none (slots [] [] [] output) m := by
  rw [accepts_iff]
  constructor
  · rintro ⟨stop, answer⟩
    have tr := (run_trace p fuel (some .header) (initial K input)).2
    rw [initial_eq, stop, answer] at tr
    exact ⟨_, Nat.sub_le _ _, tr⟩
  · rintro ⟨m, le, tr⟩
    obtain ⟨s, hs, eq⟩ := follow tr (initial K input) (initial_eq input) (fuel-m)
    rw [Nat.sub_add_cancel le, run_none] at eq
    rw [eq]
    exact ⟨rfl,hs⟩

/-- A successful replay gives the Mathlib TM2 output at the actual
number of transitions consumed, without a burst or halt adjustment. -/
theorem replay_outputs [Fintype L] (e : L) (p : Body K L) (input output : List Bool) (fuel : ℕ)
    (ok : accepts (run (framed e p) fuel (some .header) (initial K input)) output = true) :
    Nonempty (Turing.TM2OutputsInTime (device e p).tm input (some output)
      (fuel - (run (framed e p) fuel (some .header) (initial K input)).1)) := by
  obtain ⟨stop, answer⟩ := (accepts_iff _ _).mp ok
  have tr := (run_trace (framed e p) fuel (some .header) (initial K input)).2
  rw [initial_eq, stop, answer] at tr
  exact Trace.outputs tr le_rfl

end HasseCounting.Stack.Replay
