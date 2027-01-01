import HasseFlowHistory
import HasseFlowReplay

/-! A standalone flow stops at a fresh label before its private halt.
Every earlier configuration, including that exit itself, can be used
to continue the enclosing program. Only the control label is relocated.
The sparse cells are used exactly as returned by the standalone run. -/
namespace HasseCounting.Stack

variable {K L M : Type}

private theorem mount_twice {S : Type} (c : Code K S) (f : S → L) (g : L → M) :
    (c.mount (fun k => k) f).mount (fun k => k) g =
      c.mount (fun k => k) (fun x => g (f x)) := by
  induction c with
  | jump => rfl
  | halt => rfl
  | put k b c ih => exact congrArg (Code.put k b) ih
  | take k f ih => exact congrArg (Code.take k) (funext ih)

namespace Flow

theorem map_entry (p : Flow K) (ι : p.Lbl → L) (n : L) (g : L → M) :
    g (p.entry ι n) = p.entry (fun x => g (ι x)) (g n) := by
  induction p generalizing n with
  | seq p q left right =>
    rw [entry, left, right, entry]
  | _ => rfl

/-- Relabel both the internal addresses and the continuation. This also
covers the dependent family of continuations of a routine call. -/
theorem map_code (p : Flow K) (ι : p.Lbl → L) (n : L) (g : L → M) (x : p.Lbl) :
    (p.code ι n x).mount (fun k => k) g = p.code (fun y => g (ι y)) (g n) x := by
  induction p generalizing n with
  | nop => exact x.elim
  | step c => exact mount_twice c (fun _ => n) g
  | seq p q left right =>
    change p.Lbl ⊕ q.Lbl at x
    cases x with
    | inl i => rw [code, left, map_entry q _ n g, code]
    | inr j => exact right (ι := fun y => ι (.inr y)) (n := n) (x := j)
  | test c p q left right =>
    change Unit ⊕ (p.Lbl ⊕ q.Lbl) at x
    rcases x with a | (i | j)
    · rw [code, code, mount_twice]
      apply congrArg (fun f : Bool → M => c.mount (fun k => k) f)
      funext b
      cases b
      · exact q.map_entry _ _ g
      · exact p.map_entry _ _ g
    · exact left (ι := fun y => ι (.inr (.inl y))) (n := n) (x := i)
    · exact right (ι := fun y => ι (.inr (.inr y))) (n := n) (x := j)
  | loop c p body =>
    change Unit ⊕ p.Lbl at x
    cases x with
    | inl a =>
      rw [code, code, mount_twice]
      apply congrArg (fun f : Bool → M => c.mount (fun k => k) f)
      funext b
      cases b
      · rfl
      · exact p.map_entry _ _ g
    | inr i => exact body (ι := fun y => ι (.inr y)) (n := ι (.inl ())) (x := i)
  | @call S E _ _ r s k cont =>
    change S ⊕ (Σ e : E, (k e).Lbl) at x
    rcases x with i | ⟨e,j⟩
    · rw [code, code, mount_twice]
      apply congrArg (fun f : S ⊕ E → M => (r i).mount (fun a => a) f)
      funext b
      cases b with
      | inl => rfl
      | inr e => exact (k e).map_entry _ _ g
    · exact cont e (ι := fun y => ι (.inr ⟨e,y⟩)) (n := n) (x := j)

end Flow

variable {P : Program K L} {p : Flow K}

/-- The inner option is the flow's own exit. The outer option in a
program counter denotes a machine halt and must be kept separate. -/
def Site.relocate (site : Site P p) : Option p.Lbl → L
  | none => site.next
  | some i => site.addr i

variable [DecidableEq K]

theorem Site.lift_trace (site : Site P p) {i j : Option (Option p.Lbl)}
    {s t : Store K} {n : ℕ} (tr : Trace (Replay.standalone p) i s j t n)
    (live : j.isSome = true) :
    Trace P (i.map site.relocate) s (j.map site.relocate) t n := by
  induction tr with
  | refl => exact .refl
  | @step a s b u l v m e tail ih =>
    cases a with
    | none =>
      have stop : (b,u) = (none,s) := e.symm
      cases stop
      obtain ⟨rfl, _, _⟩ := trace_none tail
      exact (Bool.false_ne_true live).elim
    | some x =>
      refine .step ?_ (ih live)
      change execute (P (site.addr x)) s = _
      change execute (p.code some none x) s = (b,u) at e
      have atLabel : P (site.addr x) = (p.code some none x).mount (fun k => k) site.relocate :=
        (site.placed x).trans (p.map_code some none site.relocate x).symm
      rw [atLabel, execute_relabel, e]

namespace Replay

/-- Retain the unused fuel and control label. Compare sparse stores
extensionally, since their list order can depend on earlier writes. -/
def view (P : Program K L) (fuel : ℕ) (pc : Option L) (cells : Cells K) :
    ℕ × Option L × Store K :=
  let r := run P fuel pc cells
  (r.1, r.2.1, store r.2.2)

theorem view_eq (P : Program K L) (fuel : ℕ) (pc : Option L) {v w : Cells K}
    (same : store v = store w) : view P fuel pc v = view P fuel pc w := by
  induction fuel generalizing pc v w with
  | zero => exact congrArg (fun s => (0, pc, s)) same
  | succ fuel ih =>
    cases pc with
    | none => exact congrArg (fun s => (fuel+1, (none : Option L), s)) same
    | some i =>
      have eq := (issue_eq (P i) v).symm.trans
        ((congrArg (execute (P i)) same).trans (issue_eq (P i) w))
      change view P fuel (issue (P i) v).1 (issue (P i) v).2 =
        view P fuel (issue (P i) w).1 (issue (P i) w).2
      have samePC := congrArg Prod.fst eq
      rw [show (issue (P i) v).1 = (issue (P i) w).1 from samePC]
      exact ih _ (congrArg Prod.snd eq)

theorem view_append {pc next : Option L} {v w : Cells K} {n : ℕ}
    (tr : Trace P pc (store v) next (store w) n) (fuel : ℕ) :
    view P (fuel+n) pc v = view P fuel next w := by
  obtain ⟨u, same, eq⟩ := follow tr v rfl fuel
  exact (show view P (fuel+n) pc v = view P fuel next u by unfold view; rw [eq]).trans
    (view_eq P fuel next same)

/-- A checkpoint includes the next instruction. At the exact return,
it points to the fresh exit. One step later the private halt has fired. -/
def checkpoint (p : Flow K) (v : Cells K) (elapsed : ℕ) :=
  run (standalone p) elapsed (some (p.entry some none)) v

/-- A live local counter certifies that the whole prefix can be
embedded, even without knowing when the call will return. -/
theorem checkpoint_trace (site : Site P p) (v : Cells K) (elapsed : ℕ)
    (live : (checkpoint p v elapsed).2.1.isSome = true) :
    Trace P (some site.beginAt) (store v)
      ((checkpoint p v elapsed).2.1.map site.relocate)
      (store (checkpoint p v elapsed).2.2) elapsed := by
  have used (n : ℕ) (pc : Option (Option p.Lbl)) (s : Cells K)
      (h : (run (standalone p) n pc s).2.1.isSome = true) :
      (run (standalone p) n pc s).1 = 0 := by
    induction n generalizing pc s with
    | zero => rfl
    | succ n ih =>
      cases pc with
      | none => exact (Bool.false_ne_true h).elim
      | some i => exact ih (issue (standalone p i) s).1 (issue (standalone p i) s).2 h
  have tr := (run_trace (standalone p) elapsed (some (p.entry some none)) v).2
  rw [used elapsed (some (p.entry some none)) v live, Nat.sub_zero] at tr
  have lifted := site.lift_trace tr live
  rw [Option.map_some, Flow.map_entry p some none site.relocate] at lifted
  exact lifted

theorem checkpoint_live {s t : Store K} {n : ℕ} {v : Cells K}
    (steps : Runs p s t n) (start : store v = s) (elapsed : ℕ) :
    (checkpoint p v elapsed).2.1.isSome = true ↔ elapsed ≤ n := by
  have placed : Placed (standalone p) p some none := fun _ => rfl
  have stop : Trace (standalone p) (some none) t none t 1 := .step rfl .refl
  have halt := (steps.trace placed).append stop
  rw [← start, Nat.add_comm 1 n] at halt
  have boundary := halt_boundary halt elapsed
  constructor
  · intro live
    by_contra! late
    obtain ⟨_, _, eq⟩ := boundary.1 late
    rw [checkpoint, eq] at live
    exact Bool.false_ne_true live
  · intro early
    have live := boundary.2 (by omega)
    unfold checkpoint
    cases eq : (run (standalone p) elapsed (some (p.entry some none)) v).2.1 with
    | none => exact (live eq).elim
    | some => rfl

end Replay
end HasseCounting.Stack
