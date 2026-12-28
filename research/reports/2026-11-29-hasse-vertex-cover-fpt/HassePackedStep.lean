import HassePackedStack
import HasseStepLog

/-! Interpret a control label on runs of identical bits. Each call
to issue handles just one finite instruction tree. No loop is batched. -/
namespace HasseCounting.Stack.Packed

variable {K L : Type}
abbrev Memory (K : Type) := K → Tape

def unpack (s : Memory K) : Store K := fun k => expand (s k)

variable [DecidableEq K]

theorem unpack_write (s : Memory K) (k : K) (x : Tape) :
    unpack (Function.update s k x) = Function.update (unpack s) k (expand x) := by
  funext j
  by_cases h : j = k <;> simp [unpack, Function.update_apply, h]

def issue : Code K L → Memory K → Option L × Memory K
  | .jump i, s => (some i, s)
  | .halt, s => (none, s)
  | .put k b q, s => issue q (Function.update s k ((b,0) :: s k))
  | .take k f, s =>
    let r := pop (s k)
    issue (f r.1) (Function.update s k r.2)

theorem issue_eq (q : Code K L) (s : Memory K) :
    execute q (unpack s) = ((issue q s).1, unpack (issue q s).2) := by
  induction q generalizing s with
  | jump => rfl
  | halt => rfl
  | put k b q ih =>
    rw [issue, ← ih, unpack_write] <;> rfl
  | take k f ih =>
    let v := Function.update s k (pop (s k)).2
    change execute (.take k f) (unpack s) =
      ((issue (f (pop (s k)).1) v).1, unpack (issue (f (pop (s k)).1) v).2)
    rw [← ih]
    unfold v
    rw [unpack_write, (pop_spec (s k)).1, (pop_spec (s k)).2] <;> rfl

def advance (P : Program K L) : ℕ → Option L → Memory K → Option L × Memory K
  | 0, i, s => (i, s)
  | _+1, none, s => (none, s)
  | n+1, some i, s =>
    let r := issue (P i) s
    advance P n r.1 r.2

theorem advance_live (P : Program K L) (n : ℕ) (i : Option L) (s : Memory K)
    (live : (advance P n i s).1 ≠ none) :
    Trace P i (unpack s) (advance P n i s).1 (unpack (advance P n i s).2) n := by
  induction n generalizing i s with
  | zero => exact .refl
  | succ n ih =>
    cases i with
    | none => exact (live rfl).elim
    | some j => exact .step (issue_eq (P j) s) (ih (issue (P j) s).1 (issue (P j) s).2 live)

/-- At a live cursor return the actual next pair, even on the
last instruction. Expansion is for the statement only. -/
def edge (P : Program K L) (i : L) (s : Memory K) : Replay.Edge K L :=
  let r := issue (P i) s
  (cfg (some i) (unpack s), cfg r.1 (unpack r.2))

theorem log_edge {P : Program K L} {i : Option L} {s t : Store K}
    {es : List (Replay.Edge K L)} {n : ℕ} {j : L} {u : Memory K}
    (links : Replay.Linked P (cfg i s) es (cfg none t))
    (tr : Trace P i s (some j) (unpack u) n) :
    es[n]? = some (edge P j u) := by
  obtain ⟨b, hit, step⟩ := links.at_trace tr (by simp)
  change some (Turing.TM2.stepAux (compile (P j)) none (unpack u)) = some b at step
  rw [compile_exact, issue_eq] at step
  rw [hit, ← Option.some.inj step] <;> rfl

end HasseCounting.Stack.Packed
