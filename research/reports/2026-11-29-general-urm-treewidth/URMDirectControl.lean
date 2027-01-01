import URMDirectSave

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
open Sequential.Serial.Memory.Frame (marks)
open KeyBits (tag)
open Linker.Producer

/-- Entry, completion and between-child calls. Tags and names
are delivered as plain bits, in their original order. -/
structure Ports (α : Type) where
  enterOne : α → α
  enterTwo : α → α
  leaf : α → α
  one : Bool → List Bool → α → α
  edge : List Bool → List Bool → α → α
  left : α → α
  right : α → α

inductive Mode where
  | down
  | up
  | done
  | bad

structure Machine (α : Type) where
  pc : Mode
  input : List Bool
  stack : List Bool
  clock : List Bool
  user : α
  work : ℕ

variable {α : Type} (f : Ports α)

/-- Codes in pop order are 00 stop, 01 left, 10 right, 110
edge and 111d unary. A saved segment ends at its own stop.
Allow three per tested pop and two per push. Costs here omit
the client calls. No step inspects a meter or a depth. -/
def step : Machine α → Machine α
  | ⟨.down,false::false::xs,s,c,z,p⟩ => ⟨.up,xs,s,c,f.leaf z,p+6⟩
  | ⟨.down,false::true::xs,s,c,z,p⟩ =>
    ⟨.down,xs,false::true::s,c,f.enterTwo z,p+10⟩
  | ⟨.down,true::false::d::xs,s,c,z,p⟩ =>
    let a := saveTag xs (false::s) (p+11)
    ⟨.down,a.rest,true::true::true::d::a.out,c,f.enterOne z,a.cost+8⟩
  | ⟨.down,true::true::xs,s,c,z,p⟩ =>
    let a := saveEdge c xs s (p+6)
    ⟨.down,a.1.rest,true::true::false::a.1.out,a.2,f.enterOne z,a.1.cost+6⟩
  | ⟨.up,xs,false::false::s,c,z,p⟩ => ⟨.done,xs,s,c,z,p+6⟩
  | ⟨.up,xs,false::true::s,c,z,p⟩ => ⟨.down,xs,true::false::s,c,f.left z,p+10⟩
  | ⟨.up,xs,true::false::s,c,z,p⟩ => ⟨.up,xs,s,c,f.right z,p+6⟩
  | ⟨.up,xs,true::true::false::s,c,z,p⟩ =>
    let a := turn false s [] (p+9)
    let b := turn false a.rest [] a.cost
    ⟨.up,xs,b.rest,c,f.edge b.out a.out z,b.cost⟩
  | ⟨.up,xs,true::true::true::d::s,c,z,p⟩ =>
    let a := turn false s [] (p+12)
    ⟨.up,xs,a.rest,c,f.one d a.out z,a.cost⟩
  | ⟨.done,xs,s,c,z,p⟩ => ⟨.done,xs,s,c,z,p⟩
  | a => { a with pc := .bad }

def run : ℕ → Machine α → Machine α
  | 0, v => v
  | j+1, v => run j (step f v)

theorem run_one (v : Machine α) : run f 1 v = step f v := rfl

theorem run_add (i j : ℕ) (v : Machine α) :
    run f (i+j) v = run f j (run f i v) := by
  induction i generalizing v with
  | zero => simp only [zero_add,run]
  | succ i ih => rw [Nat.succ_add]; exact ih (step f v)

variable {t k : ℕ}

def fold : Outline (t+1) k → α → α
  | .leaf, z => f.leaf z
  | .join l r, z => f.right (fold r (f.left (fold l (f.enterTwo z))))
  | .add i u, z => f.one false (tag i.val []) (fold u (f.enterOne z))
  | .drop i u, z => f.one true (tag i.val []) (fold u (f.enterOne z))
  | .edge i j e u, z => f.edge (tag i.val (tag j.val [])) (names e) (fold u (f.enterOne z))

def span : Outline (t+1) k → ℕ
  | .leaf => 1
  | .join l r => 1 + span l + 1 + span r + 1
  | .add _ u | .drop _ u | .edge _ _ _ u => 1 + span u + 1

def charge : Outline (t+1) k → ℕ
  | .leaf => 6
  | .join l r => charge l + charge r + 26
  | .add i u | .drop i u => charge u + 14*(i.val+1) + 34
  | .edge i j _ u => charge u + 14*(i.val+1+(j.val+1)) + 19*(2*(k+1)) + 33

def boot (c xs : List Bool) (z : α) : Machine α := ⟨.down,xs,[false,false],c,z,4⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.run_one
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.run_add
