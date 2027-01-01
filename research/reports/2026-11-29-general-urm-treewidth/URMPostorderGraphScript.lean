import URMPostorderGraphPlan

/-!
Postorder script for the five numbered operations. The command carries
only slots, masks and a signed value. A leaf receives two singletons,
a unary instruction one singleton, and a join the two child tables,
with the right child on top. A missing table and an empty table are
distinct at the semantic level. The execution proof never underflows.
-/
namespace URMBitRun.Graph.Script

open Trial URMSeparator.Slots
variable {p w t : Nat}

inductive Unary (t : Nat) where
  | add (i : Fin (t+1))
  | drop (i : Fin (t+1))
  | edge (i j : Fin (t+1)) (required allowed : Bool) (weight : Int)
  deriving DecidableEq, Repr

inductive Cmd (t : Nat) where
  | leaf
  | one (u : Unary t)
  | join
  deriving DecidableEq, Repr

abbrev Code (p w t : Nat) := Tree t (Row p w)
abbrev Table := List Word
abbrev Env (t : Nat) := List (Cmd t) × List Table

def edge (i j : Fin (t+1)) (e : Row p w) : Cmd t :=
  .one (.edge i j e.2.1 e.2.2.1 e.2.2.2.toInt)

def emit : Code p w t → List (Cmd t) → List (Cmd t)
  | .leaf, tail => .leaf::tail
  | .add _ i d, tail => emit d (.one (.add i)::tail)
  | .drop _ i d, tail => emit d (.one (.drop i)::tail)
  | .edge e i j d, tail => emit d (edge i j e::tail)
  | .join l r, tail => emit l (emit r (.join::tail))

theorem length_emit (d : Code p w t) (tail : List (Cmd t)) :
    (emit d tail).length = d.nodes + tail.length := by
  induction d generalizing tail <;> simp only [emit,Tree.nodes,List.length_cons, *] <;> omega

/-- The remaining local functions operate on rows. Inputs are bit
strings and successful proposals are collected by right insertion. -/
structure Rules (t : Nat) where
  branch : Cmd t → Word → Word → Nat → Option Word
  put : Word → Table → Table

def dummy : Table := [[]]

def args : Env t → Table × Table × List Table
  | (.one _::_,x::xs) => (x,dummy,xs)
  | (.join::_,y::x::xs) => (x,y,xs)
  | (_,xs) => (dummy,dummy,xs)

def jobs (a : Rules t) : Jobs (Env t) Word Word Word Table where
  left e := (args e).1
  right e := (args e).2.1
  branch e := a.branch (e.1.headD .leaf)
  put := a.put
  empty := []
  save e z := (e.1.tail,z::(args e).2.2)

variable (a : Rules t) (j h : Nat)

def combine (c : Cmd t) (x y : Table) : Table :=
  (raw h x y (a.branch c)).foldr a.put []

def table : Code p w t → Table
  | .leaf => combine a h .leaf dummy dummy
  | .add _ i d => combine a h (.one (.add i)) (table d) dummy
  | .drop _ i d => combine a h (.one (.drop i)) (table d) dummy
  | .edge e i j d => combine a h (edge i j e) (table d) dummy
  | .join l r => combine a h .join (table l) (table r)

/-- Only actual intermediate tables have a size obligation. -/
def Fits (d : Code p w t) : Prop :=
  (table a h d).length ≤ 2^j ∧
  match d with
  | .leaf => True
  | .add _ _ u | .drop _ _ u | .edge _ _ _ u => Fits u
  | .join l r => Fits l ∧ Fits r

theorem Fits.bound {d : Code p w t} (ok : Fits a j h d) : (table a h d).length ≤ 2^j := by
  rw [Fits.eq_def] at ok
  exact ok.1

def Block (n : Nat) (u v : Env t) :=
  (jobs a).Fits j h n u ∧ (jobs a).eval h n u = v

private theorem append {n m : Nat} {u v z : Env t}
    (x : Block a j h n u v) (y : Block a j h m v z) : Block a j h (n+m) u z := by
  induction n generalizing u with
  | zero =>
    have e : u = v := x.2
    rw [Nat.zero_add,e]; exact y
  | succ n ih =>
    have b := ih (u := (jobs a).node h u) ⟨x.1.2.2,x.2⟩
    rw [Nat.succ_add]
    exact ⟨⟨x.1.1,x.1.2.1,b.1⟩,b.2⟩

private theorem unary (op : Unary t) (x : Table) (tail : List (Cmd t)) (stack : List Table)
    (le : x.length ≤ 2^j) : Block a j h 1 (.one op::tail,x::stack)
      (tail,combine a h (.one op) x dummy::stack) :=
  ⟨⟨le,Nat.pow_pos (by decide),trivial⟩,rfl⟩

theorem execute (d : Code p w t) (ok : Fits a j h d)
    (tail : List (Cmd t)) (stack : List Table) :
    Block a j h d.nodes (emit d tail,stack) (tail,table a h d::stack) := by
  induction d generalizing tail stack with
  | leaf => exact ⟨⟨Nat.pow_pos (by decide),Nat.pow_pos (by decide),trivial⟩,rfl⟩
  | add x i d ih =>
    exact append a j h (ih ok.2 _ stack) (unary a j h (.add i) _ tail stack (Fits.bound a j h ok.2))
  | drop x i d ih =>
    exact append a j h (ih ok.2 _ stack) (unary a j h (.drop i) _ tail stack (Fits.bound a j h ok.2))
  | edge e i k d ih =>
    exact append a j h (ih ok.2 _ stack)
      (unary a j h (.edge i k e.2.1 e.2.2.1 e.2.2.2.toInt) _ tail stack (Fits.bound a j h ok.2))
  | join l r il ir =>
    have endStep : Block a j h 1 (.join::tail,table a h r::table a h l::stack)
        (tail,table a h (.join l r)::stack) := ⟨⟨Fits.bound a j h ok.2.1,Fits.bound a j h ok.2.2,trivial⟩,rfl⟩
    exact append a j h (append a j h (il ok.2.1 _ stack)
      (ir ok.2.2 (.join::tail) (table a h l::stack))) endStep

theorem scheduled (d : Code p w t) (ok : Fits a j h d) :
    (rounds (j+(j+h)) d.nodes).foldr (fun w => (jobs a).event j h (value w))
      ((emit d [],[]),[]) = (([],[table a h d]),[]) := by
  have b := execute a j h d ok [] []
  have e := (jobs a).passes j h d.nodes _ b.1
  rw [b.2] at e
  exact e

end URMBitRun.Graph.Script

#print axioms URMBitRun.Graph.Script.length_emit
#print axioms URMBitRun.Graph.Script.execute
#print axioms URMBitRun.Graph.Script.scheduled
