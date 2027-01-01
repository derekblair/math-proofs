import URMPostorderGraphDispatch

/-!
Open the ready bank in place. The two operand tapes become the two
Lookup inputs. Park the accumulator, script and waiting stack. At the
gate's return, use only the rows actually delivered and restore the
operands from the two input stacks. The final update is a list operation.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Attend
open Trial Script
variable {t j w h n K L : Nat}

abbrev Fetch := Word × Gate × Lookup.Pair

structure State where
  parked : Switch.State
  readers : Gate × Lookup.Pair

def cells (s : State) := Switch.credit s.parked + Gate.size Lookup.store s.readers

def inside (cs : Lookup.Tape) (b : Nat) (s : Switch.State) (x : Fetch) : Dispatch.Port State :=
  (x.1,⟨cs,b,some (.worker ⟨s,x.2⟩)⟩)

def seek (input : Lookup.Tape) : Lookup.State := ⟨.seek,[],0,input,[],[],false⟩

def beginRead (j h : Nat) (u : Word) (cs : Lookup.Tape) (b : Nat)
    (s : Switch.State) : Dispatch.Port State :=
  inside cs b {s with l := [], r := []} (u,Gate.ready j h,seek s.l,seek s.r)

variable (w h : Nat) (best : Keyed.Best) (branch : Keyed.Branch t j)

def update (cs : Lookup.Tape) (b : Nat) (s : Switch.State) (a : Fetch) : Dispatch.Port State :=
  let u := a.1
  let z := a.2.2
  let c := (Tape.view w t cs).headD .leaf
  let offer := (Lookup.output z.1).bind fun x => (Lookup.output z.2).bind fun y =>
    (Keyed.rules best branch).branch c x y (value (Fields.read j h u).proposal)
  let acc := match offer with
    | some row => Lookup.encode (Keyed.insert j best row (Tape.unpack s.acc []))
    | none => s.acc
  let bank := {s with l := z.1.input, r := z.2.input, acc := acc}
  (u,⟨cs,b,some (.post (decide (value u = 0)) bank)⟩)

def worker : Dispatch.Worker State := fun z =>
  let d := z.2
  match d.data with
  | some (.ready s) => beginRead j h z.1 d.script d.slots s
  | some (.worker s) =>
    let a := Gate.dispatch Lookup.route (z.1,s.readers)
    if a.1 then update w h best branch d.script d.slots s.parked a.2
    else inside d.script d.slots s.parked a.2
  | _ => z

def used := Dispatch.cost cells

def extra (cs : Lookup.Tape) (b : Nat) (s : Switch.State) :=
  2*cs.length+b+3+Switch.credit s

/-- A Call counts transitions strictly before the returning one. -/
theorem fetch (cs : Lookup.Tape) (b : Nat) (s : Switch.State) {a z : Fetch}
    (r : Call (Gate.dispatch Lookup.route) (Gate.size Lookup.store) K a n z)
    (fit : K+extra cs b s ≤ L) (last : used (update w h best branch cs b s z) ≤ L) :
    Span (Dispatch.step (worker w h best branch)) used L
      (inside cs b s a) (n+1) (update w h best branch cs b s z) := by
  induction r with
  | ret ok e =>
    refine .next ?_ ?_ (.stop last)
    · simp only [used,Dispatch.cost,inside,Handoff.cells,Commit.bits,cells,extra] at *
      omega
    · simp only [Dispatch.step,inside,worker,e,ite_true]
  | more ok e _ ih =>
    refine .next ?_ ?_ (ih last)
    · simp only [used,Dispatch.cost,inside,Handoff.cells,Commit.bits,cells,extra] at *
      omega
    · simp only [Dispatch.step,inside,worker,e,Bool.false_eq_true,ite_false]

def parked (e : Env t) (x : Table) : Switch.State :=
  {Commit.bank e x with l := [], r := []}

def delivered (j h : Nat) (e : Env t) (u : Word) : Fetch :=
  (u,Gate.ready j h,Lookup.result (args e).1 (args e).2.1 (Fields.read j h u))

theorem correct (e : Env t) (x : Table) (u : Word) (len : u.length = j+(j+h))
    (code : Commit.exactCode w e.1) :
    update w h best branch (Trial.Cursor.file w e.1) (t+1) (parked e x) (delivered j h e u) =
      (u,Commit.post w e ((Ledger.work best branch).add j h e (value u) x)
        (decide (value u = 0))) := by
  have g := Lookup.grid_access j h (args e).1 (args e).2.1
    ((Keyed.rules best branch).branch (e.1.headD .leaf)) u len
  unfold Commit.exactCode at code
  dsimp only at g
  simp only [update,delivered,code,g,Jobs.add,Jobs.proposal,Ledger.work,jobs,
    parked,Commit.bank,Tape.unframe]
  cases grid j h (args e).1 (args e).2.1
    ((Keyed.rules best branch).branch (e.1.headD .leaf)) (value u) <;> rfl

end URMBitRun.Graph.Attend

#print axioms URMBitRun.Graph.Attend.worker
#print axioms URMBitRun.Graph.Attend.fetch
#print axioms URMBitRun.Graph.Attend.correct
