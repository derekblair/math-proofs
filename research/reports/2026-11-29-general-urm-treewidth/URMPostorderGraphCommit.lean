import URMPostorderGraphService
import URMPostorderTrialClose

/-!
The return half of a keyed offer. The worker has restored the word
and operands and updated the accumulator (possibly by doing nothing).
Only the supplied zero bit selects a close. On a close the cursor
and table switch take ownership of the remaining script and tables.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Commit
open Trial Script Handoff
variable {σ : Type} {w t n : Nat}

inductive Store (σ : Type) where
  | worker (x : σ)
  | post (zero : Bool) (s : Switch.State)
  | flush (s : Close.State)
  | ready (s : Switch.State)

abbrev DeskOf (σ : Type) := Desk (Store σ)

def bits (v : σ → Nat) : Store σ → Nat
  | .worker x => v x+3
  | .post _ s | .ready s => Switch.credit s+3
  | .flush s => Close.cells s+3

def flushing (b : Nat) (s : Close.State) : DeskOf σ := ⟨[],b,some (.flush s)⟩

def handle (f : Handler (DeskOf σ)) : Handler (DeskOf σ)
  | (u,⟨cs,b,some (.post false x)⟩) => (true,u,⟨cs,b,some (.ready x)⟩)
  | (u,⟨cs,b,some (.post true x)⟩) =>
    (false,u,flushing b (⟨.discard,cs,[],false,false⟩,{x with pc := .clearL, next := .zero}))
  | (u,⟨_,b,some (.flush s)⟩) => match Close.step s with
    | some y => (false,u,flushing b y)
    | none => (true,u,⟨s.1.code,b,some (.ready s.2)⟩)
  | z => f z

/-- Decode waiting tables, including the delimiter of an empty table. -/
def extract : Switch.Stack → Lookup.Tape → List Table
  | [],_ => []
  | none::s,a => Tape.unpack a [] :: extract s []
  | some x::s,a => extract s (x::a)

theorem waiting (ts : List Table) : extract (Switch.stack ts) [] = ts := by
  have turn (xs a : Lookup.Tape) (s : Switch.Stack) :
      extract (xs.map some ++ s) a = extract s (xs.reverse++a) := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.cons_append,extract,ih,List.reverse_cons,List.append_assoc]
      rfl
  induction ts with
  | nil => rfl
  | cons x ts ih =>
    change extract (Switch.stash x ++ Switch.stack ts) [] = _
    rw [Switch.stash,List.append_assoc,turn,List.reverse_reverse,List.append_nil,
      List.singleton_append,extract,Tape.unframe,ih]

def read : Store σ → List Table × Table
  | .ready s =>
    let ts := extract s.saved []
    let l := Tape.unpack s.l []
    let r := Tape.unpack s.r []
    (match s.next with
      | .zero => ts
      | .one => l::ts
      | .two => r::l::ts, Tape.unpack s.acc [])
  | _ => ([],[])

def bank (e : Env t) (x : Table) :=
  {Switch.finish e with acc := Lookup.encode x}

theorem recover (e : Env t) (x : Table) (ok : Close.Safe e.1 e.2.length) :
    read (σ := σ) (.ready (bank e x)) = (e.2,x) := by
  obtain ⟨cs,ts⟩ := e
  simp only [bank,read,Switch.finish,waiting,Tape.unframe]
  cases cs with
  | nil => rfl
  | cons c cs =>
    cases c with
    | leaf => rfl
    | one op => cases ts with
      | nil => simp [Close.Safe] at ok
      | cons => rfl
    | join => cases ts with
      | nil => simp [Close.Safe] at ok
      | cons a ts =>
        cases ts with
        | nil => simp [Close.Safe] at ok
        | cons => rfl

def result (w : Nat) (e : Env t) (x : Table) : DeskOf σ :=
  ⟨Trial.Cursor.file w e.1,t+1,some (.ready (bank e x))⟩

def exactCode (w : Nat) (cs : List (Cmd t)) :=
  Tape.view w t (Trial.Cursor.file w cs) = cs

theorem suffix {cs : List (Cmd t)} (h : exactCode w cs) : exactCode w cs.tail := by
  simp only [exactCode,Tape.view,Trial.Cursor.file,Tape.unframe] at h ⊢
  cases cs with
  | nil => rfl
  | cons c cs => exact (List.cons.inj h).2

theorem decoded (e : Env t) (x : Table) (ok : Close.Safe e.1 e.2.length)
    (eq : exactCode w e.1) :
    Handoff.decode w t (read (σ := σ)) (result w e x) = (e,x) := by
  change ((Tape.view w t (Trial.Cursor.file w e.1),
    (read (σ := σ) (.ready (bank e x))).1),(read (σ := σ) (.ready (bank e x))).2) = _
  rw [recover e x ok,show Tape.view w t (Trial.Cursor.file w e.1) = e.1 from eq]

variable (f : Handler (DeskOf σ)) (v : σ → Nat)

private theorem flush (u : Word) (b : Nat) {s z : Close.State} {K : Nat}
    (h : Span Close.step Close.cells K s n z) (stop : Close.step z = none) :
    Call (handle f) (Handoff.cells (bits v)) (u.length+b+K+3)
      (u,flushing b s) n (u,⟨z.1.code,b,some (.ready z.2)⟩) := by
  induction h with
  | stop le =>
    exact .ret (by simp only [Handoff.cells,flushing,bits,List.length_nil]; omega)
      (by simp only [flushing,handle,stop])
  | next le a _ ih =>
    exact .more (by simp only [Handoff.cells,flushing,bits,List.length_nil]; omega)
      (by simp only [flushing,handle,a]) (ih stop)

def post (w : Nat) (e : Env t) (x : Table) (zero : Bool) : DeskOf σ :=
  ⟨Trial.Cursor.file w e.1,t+1,some (.post zero (bank e x))⟩

def allowance (w : Nat) (e : Env t) (x : Table) :=
  t+1+Close.cells (Close.start w e x)+3

private theorem room (w : Nat) (e : Env t) (x : Table) (z : Bool) :
    Handoff.cells (bits v) (post w e x z) ≤ allowance w e x := by
  simp only [Handoff.cells,post,bits,bank,Switch.finish,allowance,Close.cells,Close.start,
    Close.mount,Trial.Cursor.start,Trial.Cursor.cells,Switch.beginClose,Switch.credit,
    List.length_nil]
  omega

/-- Start after the proposed update. The same return handles a hit,
a rejected branch or a padded miss. Saving is mandatory at zero. -/
theorem event (w j h : Nat) (a : Rules t) (u : Word) (e : Env t) (acc : Table)
    (ok : Close.Safe e.1 e.2.length) (live : e.1 ≠ []) (eq : exactCode w e.1) :
    let x := (jobs a).add j h e (value u) acc
    let d := post (σ := σ) w e x (decide (value u = 0))
    ∃ n y, n ≤ (if value u = 0 then Close.time w e x + 1 else 0) ∧
      Call (handle f) (Handoff.cells (bits v)) (u.length+allowance w e x) (u,d) n (u,y) ∧
      Handoff.decode w t read y = (jobs a).event j h (value u) (e,acc) := by
  intro x d
  have pre := Nat.add_le_add_left (room v w e x (decide (value u = 0))) u.length
  by_cases zero : value u = 0
  · obtain ⟨n,c,l,code,_,r,stop⟩ := Close.transfer w e x ok live
    have z := flush f v u (t+1) r stop
    rw [code] at z
    refine ⟨n+1,result w (Close.saved e x) [],by rw [ite_eq_left zero]; omega,?_,?_⟩
    · refine .more (t := (u,flushing (t+1) (Close.start w e x))) pre ?_ ?_
      · change handle f (u,post w e x _) = (false,u,flushing (t+1) (Close.start w e x))
        rw [decide_eq_true zero]
        rfl
      · unfold allowance
        rw [← Nat.add_assoc,← Nat.add_assoc]
        exact z
    · rw [decoded _ _ (Close.advance e x ok) (suffix eq),Jobs.event,ite_eq_left zero]
      rfl
  · refine ⟨0,result w e x, Nat.zero_le _,.ret pre ?_,?_⟩
    · unfold d post
      rw [decide_eq_false zero]
      rfl
    · rw [decoded _ _ ok eq,Jobs.event,ite_eq_right zero]

end URMBitRun.Graph.Commit

#print axioms URMBitRun.Graph.Commit.handle
#print axioms URMBitRun.Graph.Commit.waiting
#print axioms URMBitRun.Graph.Commit.recover
#print axioms URMBitRun.Graph.Commit.suffix
#print axioms URMBitRun.Graph.Commit.decoded
#print axioms URMBitRun.Graph.Commit.event
