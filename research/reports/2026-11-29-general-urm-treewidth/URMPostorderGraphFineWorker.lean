import URMPostorderGraphFineInsert
import URMPostorderGraphOperate

/-!
The issue and opcode phases have the original transitions. Redirect
their write port to the measured insertion machine before the first
row is read. On done, hand the original accumulator bank back to the
command controller. The local proposal rule remains a callback.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.FineWorker
open Trial Width Script
open Uniform (Rule candidate splitRow changeTable)
variable {w t R C D n B : Nat} {e : Env t} {x : Table}
  {g : Rule} {branch : Keyed.Branch t (key (t+1))}

inductive State where
  | front (a : Uniform.State)
  | write (s : Switch.State) (zero : Bool) (x : FineInsert.State)

abbrev Port := Dispatch.Port State

def cells : State → Nat
  | .front a => 1+Uniform.cells a
  | .write s _ x => 4+Switch.credit s+FineInsert.cells x

def load : Commit.Store Uniform.State → Commit.Store State
  | .worker (.write s z x) => .worker (.write s z (.scan x))
  | .worker a => .worker (.front a)
  | .post z s => .post z s
  | .ready s => .ready s
  | .flush s => .flush s

def mount (a : Uniform.Port) : Port :=
  (a.1,⟨a.2.script,a.2.slots,a.2.data.map load⟩)

def write (u : Word) (cs : Lookup.Tape) (b : Nat) (s : Switch.State)
    (z : Bool) (x : FineInsert.State) : Port :=
  (u,⟨cs,b,some (.worker (.write s z x))⟩)

private def front (g : Rule) := Uniform.worker (fun _ _ => []) g

def worker (g : Rule) : Dispatch.Worker State := fun a =>
  let u := a.1
  let cs := a.2.script
  let b := a.2.slots
  match a.2.data with
  | some (.ready s) => mount (front g (u,⟨cs,b,some (.ready s)⟩))
  | some (.worker (.front y)) => mount (front g (u,⟨cs,b,some (.worker y)⟩))
  | some (.worker (.write s z x)) => match FineInsert.step x with
    | some y => write u cs b s z y
    | none => match x with
      | .scan v => (u,⟨cs,b,some (.post z {s with acc := v.input})⟩)
      | _ => a
  | _ => a

def step (g : Rule) := Dispatch.step (worker g)
def cost := Dispatch.cost cells
def space (t R D C : Nat) := Uniform.space t R D C + 2 + Measure.space R
def time (b R C : Nat) := Uniform.time b R C + (Measure.time R+1)

private def early (a : Uniform.Port) : Prop :=
  match a.2.data with
  | some (.worker (.write ..)) | some (.post ..) => False
  | _ => True

private theorem prior (a b : Uniform.Port)
    (e : Uniform.step (fun _ _ => []) g a = some b) (h : early b) : early a := by
  rcases a with ⟨u,cs,k,_ | (job | _ | _ | _)⟩
  all_goals try first | exact True.intro | contradiction
  cases job with
  | fetch | parse => exact True.intro
  | write s z x =>
    rw [Uniform.running] at e
    simp only [Uniform.worker] at e
    split at e <;> cases e <;> exact h

private theorem move (a b : Uniform.Port) (h : early a)
    (e : Uniform.step (fun _ _ => []) g a = some b) :
    step g (mount a) = some (mount b) := by
  rcases a with ⟨u,cs,k,_ | (job | _ | _ | _)⟩
  · contradiction
  · rw [Uniform.running] at e
    cases e
    cases job <;> first | rfl | contradiction
  · contradiction
  · contradiction
  · cases cs <;> first | contradiction | (cases e; rfl)

private theorem budget (a : Uniform.Port) : cost (mount a) ≤ Uniform.cost a + 2 := by
  rcases a with ⟨u,cs,k,_ | (job | _ | _ | _)⟩
  all_goals try cases job
  all_goals
    simp only [cost,Dispatch.cost,Uniform.cost,mount,Option.map_some,Option.map_none,
      Handoff.cells,load,Commit.bits,cells,Uniform.cells,FineInsert.cells]
    omega

private theorem prepare {a b : Uniform.Port}
    (h : Span (Uniform.step (fun _ _ => []) g) Uniform.cost B a n b) (last : early b) :
    early a ∧ Span (step g) cost (B+2+Measure.space R) (mount a) n (mount b) := by
  have fit (x : Uniform.Port) (small : Uniform.cost x ≤ B) : cost (mount x) ≤ B+2+Measure.space R :=
    Nat.le_trans (budget x) (by omega)
  induction h with
  | stop small => exact ⟨last,.stop (fit _ small)⟩
  | next small e _ ih =>
    obtain ⟨ok,q⟩ := ih last
    have hp := prior _ _ e ok
    exact ⟨hp,.next (fit _ small) (move _ _ hp e) q⟩

private theorem store (g : Rule) (pos : 0 < R)
    (lim : Ledger.Limited (Bitmap.compete R R) branch R)
    (s : Ledger.Valid w (key (t+1)) R D C e x)
    (u : Word) (z : Bool) (c : Option (Keyed.Entry (key (t+1))))
    (size : ∀ y, c = some y → y.2.length = R) :
    ∃ n, n ≤ FineInsert.time (key (t+1)) R + 1 ∧
      Span (step g) cost (u.length+space t R D C)
        (mount (Uniform.applyRow u (Trial.Cursor.file w e.1) (t+1) (Commit.bank e x) z
          (c.map splitRow))) n
        (u,Commit.post w e (changeTable (Bitmap.compete R R) x c) z) := by
  let B := u.length+space t R D C
  have after (y : Table) (ok : Ledger.Packed (key (t+1)) R y) :
      cost (u,Commit.post w e y z) ≤ B := by
    have a := Nat.le_trans (Teller.capacity cells w e y z).2 (Teller.reserve {s with acc := ok})
    change u.length+Handoff.cells (Commit.bits cells) (Commit.post w e y z) ≤ B
    simp only [B,space,Uniform.space]
    omega
  cases c with
  | none => exact ⟨0,Nat.zero_le _,.stop (after x s.acc)⟩
  | some y =>
    let v := Keyed.insert (key (t+1)) (Bitmap.compete R R) (Keyed.pack y) x
    have endRoom := after v (Ledger.insert lim s.acc y (size y rfl))
    have a := Nat.le_trans (Teller.capacity cells w e [] z).1
      (Teller.reserve {s with acc := Ledger.vacant})
    obtain ⟨n,le,p⟩ := FineInsert.pass pos lim s.acc y (size y rfl)
    have q := p.lift (g := step g) (space := cost) (limit := B)
      (write u (Trial.Cursor.file w e.1) (t+1) (Commit.bank e []) z)
      (by
        intro y hy
        simp only [cost,Dispatch.cost,write,Handoff.cells,Commit.bits,cells,B,space,Uniform.space,
          FineInsert.space,Commit.result] at a hy ⊢
        omega)
      (by intro q r h; simp only [write,step,Dispatch.step,worker,h])
    exact ⟨n+1,Nat.succ_le_succ le,q.append (.next
      (q.bound q.run (Nat.le_refl _)) rfl (.stop endRoom))⟩

theorem computes (pos : 0 < R) (lim : Ledger.Limited (Bitmap.compete R R) branch R)
    (law : Uniform.Implements g branch) (w D C : Nat) :
    Dispatch.Computes (worker g) cells (Bitmap.compete R R) branch w (proposal (t+1)) R D C
      (space t R D C) (time (t+1) R C) := by
  intro e x s live u len y
  obtain ⟨n,o,eq,le,a⟩ := Uniform.prepare (fun _ _ => []) g s live u len
  have first := (prepare (R := R) a True.intro).2
  rw [Nat.add_assoc u.length, Nat.add_assoc u.length] at first
  obtain ⟨same,sz⟩ := Uniform.effect lim e x u
  obtain ⟨m,fee,b⟩ := store g pos lim s u (decide (value u = 0)) (candidate branch e u) sz
  unfold y
  rw [same]
  have issue := move (Uniform.opened w e x u o) _ True.intro (Uniform.offer (fun _ _ => []) g law w e x u len o eq)
  refine ⟨n+(m+1),?_,first.append (.next (first.bound first.run (Nat.le_refl _)) issue b)⟩
  unfold time Uniform.time
  unfold FineInsert.time at fee
  omega

end URMBitRun.Graph.FineWorker

#print axioms URMBitRun.Graph.FineWorker.worker
#print axioms URMBitRun.Graph.FineWorker.computes
