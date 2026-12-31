import URMPostorderTrialCursor

/-!
A complete local handoff starting with the accumulated table, the
reset operands and the current command still on tape. The next arity
is derived by the cursor. No abstract stack read by the controller.
-/
namespace URMBitRun.Trial.Close
open Graph.Script
variable {t w p : Nat}

def Safe : List (Cmd t) → Nat → Prop
  | [], _ => True
  | .leaf::cs, n => Safe cs (n+1)
  | .one _::cs, n => 1 ≤ n ∧ Safe cs n
  | .join::cs, n => 2 ≤ n ∧ Safe cs (n-1)

theorem script (d : Code p w t) (cs : List (Cmd t)) (n : Nat) (tail : Safe cs (n+1)) :
    Safe (emit d cs) n := by
  induction d generalizing n cs with
  | leaf => exact tail
  | add _ _ _ ih | drop _ _ _ ih | edge _ _ _ _ ih =>
    rw [emit]; apply ih; exact ⟨by omega,tail⟩
  | join _ _ l r =>
    rw [emit]; apply l; apply r; rw [Safe,Nat.add_sub_cancel]
    exact ⟨by omega,tail⟩

theorem advance (e : Env t) (x : Table) (ok : Safe e.1 e.2.length) :
    Safe e.1.tail (x::(args e).2.2).length := by
  obtain ⟨cs,ts⟩ := e
  cases cs with
  | nil => trivial
  | cons c cs =>
    cases c with
    | leaf => exact ok
    | one op =>
      cases ts with
      | nil => simp [Safe] at ok
      | cons => exact ok.2
    | join =>
      cases ts with
      | nil => simp [Safe] at ok
      | cons y ts =>
        cases ts with
        | nil => simp [Safe] at ok
        | cons => exact ok.2

theorem scheduled (d : Code p w t) (a : Rules t) (h k : Nat) :
    let e := (jobs a).eval h k (emit d [],[])
    Safe e.1 e.2.length := by
  have run (n : Nat) (e : Env t) (ok : Safe e.1 e.2.length) :
      let y := (jobs a).eval h n e
      Safe y.1 y.2.length := by
    induction n generalizing e with
    | zero => exact ok
    | succ n ih =>
      rw [Jobs.eval]
      apply ih
      exact advance e _ ok
  exact run k _ (script d [] 0 trivial)

theorem enough (e : Env t) (ok : Safe e.1 e.2.length) : Switch.enough e := by
  obtain ⟨cs,ts⟩ := e
  cases cs with
  | nil => trivial
  | cons c cs => cases c with
    | leaf => trivial
    | one | join => exact ok.1

abbrev State := Cursor.State × Switch.State

def step (s : State) : Option State :=
  if s.1.pc = .done then (Switch.step s.2).map (fun y => (s.1,y))
  else (Cursor.step s.1).map fun c => (c,{s.2 with next := Cursor.result c})

def cells (s : State) := Cursor.cells s.1 + Switch.credit s.2

def mount (e : Env t) (x : Table) (c : Cursor.State) : State :=
  (c,Switch.beginClose (Cursor.result c) (args e).1 (args e).2.1 x (args e).2.2)

def start (w : Nat) (e : Env t) (x : Table) := mount e x (Cursor.start w e.1)

def saved (e : Env t) (x : Table) : Env t := (e.1.tail,x::(args e).2.2)

def time (w : Nat) (e : Env t) (x : Table) :=
  Cursor.head w e.1+1+(2*Cursor.head w e.1.tail+2)+
    (Switch.size (args e).1 + Switch.size (args e).2.1 + Switch.size x + 4 +
      Switch.time (saved e x))

theorem transfer (w : Nat) (e : Env t) (x : Table) (ok : Safe e.1 e.2.length)
    (live : e.1 ≠ []) :
    let s := start w e x
    ∃ (n : Nat) (c : Cursor.State), n ≤ time w e x ∧ c.code = Cursor.file w e.1.tail ∧ c.rev = [] ∧
      Span step cells (cells s) s n (c,Switch.finish (saved e x)) ∧
      step (c,Switch.finish (saved e x)) = none := by
  intro s
  have safe := enough (saved e x) (advance e x ok)
  obtain ⟨cs,ts⟩ := e
  cases cs with
  | nil => contradiction
  | cons cmd cs =>
    let e := (cmd::cs,ts)
    obtain ⟨c,done,code,empty,arity,r⟩ := Cursor.advance w cmd cs
    have first := r.lift (g := step) (space := cells) (limit := cells s) (mount e x) (by
      intro a h
      exact Nat.add_le_add_right h _) (by
      intro a b h
      have ne : a.pc ≠ .done := by intro eq; simp [Cursor.step,eq] at h
      simp [step,mount,ne,h,Switch.beginClose])
    obtain ⟨n,le,u⟩ := Switch.handoff cs (args e).1 (args e).2.1 x (args e).2.2 safe
    have last := u.lift (g := step) (space := cells) (limit := cells s) (fun y => (c,y)) (by
      intro a h
      exact Nat.add_le_add (r.bound r.run (Nat.le_refl _)) h) (by
      intro a b h; simp [step,done,h])
    have join : mount e x c =
        (c,Switch.beginClose (Switch.arity cs) (args e).1 (args e).2.1 x (args e).2.2) := by
      rw [mount,arity]
    rw [join] at first
    refine ⟨_,c,Nat.add_le_add_left le _,code,empty,first.append last,?_⟩
    simp [step,done,Switch.finish,Switch.step]

end URMBitRun.Trial.Close

#print axioms URMBitRun.Trial.Close.script
#print axioms URMBitRun.Trial.Close.advance
#print axioms URMBitRun.Trial.Close.scheduled
#print axioms URMBitRun.Trial.Close.transfer
