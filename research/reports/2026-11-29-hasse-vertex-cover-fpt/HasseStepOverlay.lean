import HasseStepLog

/-! A saved edge supplies a store as a function. Between saved edges,
keep only the most recent write to each touched stack. In particular
an empty stack can override a nonempty one in the saved configuration. -/
namespace HasseCounting.Stack.Replay.Restore

variable {K L : Type} [DecidableEq K]

def overlay (s : Store K) : Cells K → Store K
  | [], i => s i
  | (j,v) :: xs, i => if i = j then v else overlay s xs i

theorem overlay_write (s : Store K) (k : K) (v : List Bool) (xs : Cells K) :
    overlay s (write k v xs) = Function.update (overlay s xs) k v := by
  induction xs with
  | nil =>
    funext i
    simp [overlay, write, Function.update_apply]
  | cons x xs ih =>
    obtain ⟨j,w⟩ := x
    funext i
    by_cases eq : j = k
    · subst j
      by_cases h : i = k <;> simp [write, overlay, Function.update_apply, h]
    · rw [write, ite_eq_right eq, overlay, ih]
      by_cases h : i = j
      · subst i
        rw [ite_eq_left rfl, Function.update_of_ne eq, overlay, ite_eq_left rfl]
      · rw [ite_eq_right h, Function.update_apply, Function.update_apply, overlay, ite_eq_right h]

def issueOver (s : Store K) : Code K L → Cells K → Option L × Cells K
  | .jump i, xs => (some i, xs)
  | .halt, xs => (none, xs)
  | .put k b q, xs => issueOver s q (write k (b :: overlay s xs k) xs)
  | .take k f, xs =>
    let word := overlay s xs k
    issueOver s (f word.head?) (write k word.tail xs)

theorem issue_over (s : Store K) (q : Code K L) (xs : Cells K) :
    execute q (overlay s xs) = ((issueOver s q xs).1, overlay s (issueOver s q xs).2) := by
  induction q generalizing xs with
  | jump | halt => rfl
  | put k b q ih =>
    rw [execute, ← overlay_write]
    exact ih _
  | take k f ih =>
    rw [execute, ← overlay_write]
    exact ih _ _

structure Frame (K L : Type) where
  pc : Option L
  value : Option Bool
  base : Store K
  writes : Cells K

def Frame.current (r : Frame K L) : Config K L := ⟨r.pc, r.value, overlay r.base r.writes⟩

def save (c : Config K L) : Frame K L :=
  match c with
  | ⟨pc, v, s⟩ => ⟨pc, v, s, []⟩

theorem save_current (c : Config K L) : (save c).current = c := by cases c; rfl

def stepOver (P : Program K L) (r : Frame K L) : Option (Frame K L) :=
  match r.pc with
  | none => none
  | some i =>
    let u := issueOver r.base (P i) r.writes
    some ⟨u.1, none, r.base, u.2⟩

theorem step_over (P : Program K L) (r : Frame K L) :
    (stepOver P r).map Frame.current =
      Turing.TM2.step (fun i => compile (P i)) r.current := by
  obtain ⟨pc,v,s,xs⟩ := r
  cases pc with
  | none => rfl
  | some i =>
    change _ = some (Turing.TM2.stepAux (compile (P i)) v (overlay s xs))
    rw [compile_exact, issue_over] <;> rfl

end HasseCounting.Stack.Replay.Restore
