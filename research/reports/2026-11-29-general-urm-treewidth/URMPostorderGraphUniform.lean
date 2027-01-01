import URMPostorderGraphIssue
import URMPostorderGraphOpcode
import URMPostorderGraphSplice
import URMPostorderGraphDispatch

/-!
One controller, independent of the packet, for all slot and weight
widths. The branch callback receives just a decoded instruction, two
optional rows, the proposal bits and the restored unary slot register.
It consumes the instruction and the three data fields. The accumulator
and saved tables are inaccessible to it. The competition callback
receives only the incoming and stored payloads.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Uniform
open Trial Width Script

abbrev Family := (t : Nat) → Keyed.Branch t (key (t+1))
abbrev Rule := Nat → Opcode.Op → Option Word → Option Word → Word → Option (Word × Word)

def splitRow {j : Nat} (z : Keyed.Entry j) := (word z.1,z.2)

def compile (f : Family) : Rule
  | t+1,c,some x,some y,p => (f t (Opcode.cmd t c) x y (value p)).map splitRow
  | _,_,_,_,_ => none

def Implements {t : Nat} (g : Rule) (branch : Keyed.Branch t (key (t+1))) :=
  ∀ c x y p, g (t+1) c x y p =
    (x.bind fun l => y.bind fun r => branch (Opcode.cmd t c) l r (value p)).map splitRow

theorem compiled (f : Family) (t : Nat) : Implements (compile f) (f t) := by
  intro c x y p
  cases x <;> cases y <;> rfl

inductive State where
  | fetch (s : Switch.State) (x : Issue.Stage)
  | parse (s : Switch.State) (r : OfferTicket.State) (x : Opcode.State)
  | write (s : Switch.State) (zero : Bool) (x : Splice.State)

def cells : State → Nat
  | .fetch s a => 3+Switch.credit s+Issue.cells ([],a)
  | .parse s r x => 3+Switch.credit s+OfferTicket.cells r+Opcode.cells x
  | .write s _ x => 3+Switch.credit s+Splice.cells x

abbrev Port := Dispatch.Port State

def fetch (cs : Lookup.Tape) (s : Switch.State) (x : Issue.State) : Port :=
  (x.1,⟨cs,0,some (.worker (.fetch s x.2))⟩)

def parse (u : Word) (b : Nat) (s : Switch.State) (r : OfferTicket.State)
    (x : Opcode.State) : Port :=
  (u,⟨[],b,some (.worker (.parse s r x))⟩)

def write (u : Word) (cs : Lookup.Tape) (b : Nat) (s : Switch.State)
    (z : Bool) (x : Splice.State) : Port :=
  (u,⟨cs,b,some (.worker (.write s z x))⟩)

def applyRow (u : Word) (cs : Lookup.Tape) (b : Nat) (s : Switch.State)
    (z : Bool) : Option (Word × Word) → Port
  | none => (u,⟨cs,b,some (.post z s)⟩)
  | some (k,v) => write u cs b {s with acc := []} z (Splice.start s.acc k v)

def worker (best : Keyed.Best) (g : Rule) : Dispatch.Worker State := fun a =>
  let u := a.1
  let cs := a.2.script
  let b := a.2.slots
  match a.2.data with
  | some (.ready s) =>
    fetch cs {s with l := [],r := []} (Issue.start u b s.l s.r)
  | some (.worker (.fetch s x)) => match Issue.step (u,x) with
    | some y => fetch cs s y
    | none => match x with
      | .release slots 0 0 r => parse u slots s r (Opcode.start cs)
      | _ => a
  | some (.worker (.parse s r x)) => match Opcode.step x with
    | some y => parse u b s r y
    | none => match r,x.2 with
      | .issued (l,q) p z,.done op =>
        applyRow u x.1 b {s with l := l.input,r := q.input} z
          (g b op (Lookup.output l) (Lookup.output q) p)
      | _,_ => a
  | some (.worker (.write s z x)) => match Splice.step best x with
    | some y => write u cs b s z y
    | none => (u,⟨cs,b,some (.post z {s with acc := x.input})⟩)
  | _ => a

def step (best : Keyed.Best) (g : Rule) := Dispatch.step (worker best g)
def cost := Dispatch.cost cells

theorem cost_eq (a : Port) :
    cost a = a.1.length + Handoff.cells (Commit.bits cells) a.2 := rfl

theorem running (best : Keyed.Best) (g : Rule) (u : Word) (cs : Lookup.Tape) (b : Nat)
    (a : State) :
    step best g (u,⟨cs,b,some (.worker a)⟩) =
      some (worker best g (u,⟨cs,b,some (.worker a)⟩)) := rfl

private theorem ready (best : Keyed.Best) (g : Rule) (u : Word) (cs : Lookup.Tape)
    (b : Nat) (s : Switch.State) (live : cs ≠ []) :
    step best g (u,⟨cs,b,some (.ready s)⟩) =
      some (worker best g (u,⟨cs,b,some (.ready s)⟩)) := by
  cases cs with
  | nil => exact absurd rfl live
  | cons => rfl

variable {w t R C D n : Nat} {e : Env t} {x : Table}
  {best : Keyed.Best} {g : Rule} {branch : Keyed.Branch t (key (t+1))}

def time (b R C : Nat) := Issue.time b (Ledger.frame (key b) R) + Opcode.time C +
  Splice.time (key b) R + 4

def space (t R D C : Nat) :=
  let b := t+1
  let j := key b
  Teller.space t j R D C + Issue.space b (Ledger.frame j R) +
    Opcode.space C + Splice.space j R + 3

def park (e : Env t) (x : Table) := {Commit.bank e x with l := [],r := []}

def ticket (e : Env t) (u : Word) :=
  OfferTicket.answer (args e).1 (args e).2.1 (Fields.read (key (t+1)) (proposal (t+1)) u)

def opened (w : Nat) (e : Env t) (x : Table) (u : Word) (o : Opcode.Op) :=
  parse u (t+1) (park e x) (ticket e u) (Opcode.finish (Trial.Cursor.file w e.1) o)

theorem enter (best : Keyed.Best) (g : Rule) (w : Nat) (e : Env t) (x : Table) (u : Word)
    (live : e.1 ≠ []) :
    step best g (u,Commit.result w e x) = some
      (fetch (Trial.Cursor.file w e.1) (park e x)
        (Issue.start u (t+1) (Lookup.encode (args e).1) (Lookup.encode (args e).2.1))) := by
  have nonempty : Trial.Cursor.file w e.1 ≠ [] := by
    intro nil
    have len := congrArg List.length nil
    cases eq : e.1 with
    | nil => exact live eq
    | cons c cs =>
      rw [eq] at len
      simp only [Trial.Cursor.file,List.map_cons,Lookup.encode,List.flatMap_cons,Lookup.frame,
        List.length_append,List.length_cons,List.length_nil] at len
      omega
  exact ready best g u _ (t+1) (Commit.bank e x) nonempty

theorem prepare (best : Keyed.Best) (g : Rule)
    (s : Ledger.Valid w (key (t+1)) R D C e x) (live : e.1 ≠ [])
    (u : Word) (len : u.length = total (t+1)) :
    ∃ n o, Opcode.cmd t o = e.1.headD .leaf ∧
      n ≤ Issue.time (t+1) (Ledger.frame (key (t+1)) R) + Opcode.time C + 2 ∧
      Span (step best g) cost (u.length+space t R D C)
        (u,Commit.result w e x) n (opened w e x u o) := by
  let B := u.length+space t R D C
  let cs := Trial.Cursor.file w e.1
  have a := Nat.le_trans (Teller.capacity cells w e x false).1 (Teller.reserve s)
  have small : 2*cs.length+(t+1)+Switch.credit (park e x)+3 ≤
      Teller.space t (key (t+1)) R D C := by
    refine Nat.le_trans ?_ a
    simp only [cs,park,Handoff.cells,Commit.result,Commit.bits,Commit.bank,
      Switch.credit,Switch.finish,List.length_nil]
    omega
  obtain ⟨l,r⟩ := Ledger.operands s
  obtain ⟨i,hi,run⟩ := Issue.pass u (t+1) _ (args e).1 (args e).2.1 len l r
  obtain ⟨k,o,eq,hk,read⟩ := Opcode.pass w e.1 C live s.tape s.code
  have first := run.lift (g := step best g) (space := cost) (limit := B)
    (fetch cs (park e x))
    (by
      rintro ⟨v,y⟩ h
      cases y <;>
        simp only [cost_eq,fetch,Handoff.cells,Commit.bits,cells,Issue.cells,
          List.length_nil,B,space] at h ⊢ <;> omega)
    (by rintro ⟨v,y⟩ z h; simp only [fetch,running,worker,h])
  have cap := run.bound run.run (Nat.le_refl _)
  change u.length+2+(t+1)+0+2*0+OfferTicket.cells (ticket e u) ≤ _ at cap
  have next := read.lift (g := step best g) (space := cost) (limit := B)
    (parse u (t+1) (park e x) (ticket e u))
    (by
      intro y h
      simp only [cost_eq,parse,Handoff.cells,Commit.bits,cells,List.length_nil,B,space]
      omega)
    (by intro y z h; simp only [parse,running,worker,h])
  have all := first.append (.next (first.bound first.run (Nat.le_refl _)) rfl next)
  refine ⟨_,o,eq,?_,.next ?_ (enter best g w e x u live) all⟩
  · omega
  · change u.length + Handoff.cells (Commit.bits cells) (Commit.result w e x) ≤ _
    simp only [space]
    omega

end URMBitRun.Graph.Uniform

#print axioms URMBitRun.Graph.Uniform.compiled
#print axioms URMBitRun.Graph.Uniform.worker
#print axioms URMBitRun.Graph.Uniform.prepare
