import URMPostorderGraphCommit

/-!
Open the first command of the reversed frame file. Leave its delimiter
in place and restore the script from a second copy. Parse the tag, unary
slots and masks. The remaining stack of an edge is exactly its signed
word. In particular the transition has no width parameter.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Opcode
open Trial Script
variable {t w : Nat}

inductive Op where
  | leaf | join
  | edit (drop : Bool) (i : Nat)
  | edge (required allowed : Bool) (i j : Nat) (bits : Word)
  deriving DecidableEq, Repr

def fields (w : Nat) : Cmd t → Op
  | .leaf => .leaf
  | .join => .join
  | .one (.add i) => .edit false i.val
  | .one (.drop i) => .edit true i.val
  | .one (.edge i j r a v) => .edge r a i.val j.val (word (BitVec.ofInt (w+1) v))

def index (t n : Nat) : Fin (t+1) := if h : n < t+1 then ⟨n,h⟩ else 0

/-- Interpretation of split registers, used only at the local rule boundary. -/
def cmd (t : Nat) : Op → Cmd t
  | .leaf => .leaf
  | .join => .join
  | .edit false i => .one (.add (index t i))
  | .edit true i => .one (.drop (index t i))
  | .edge r a i j v => .one (.edge (index t i) (index t j) r a (top v.length v.reverse).toInt)

theorem meaning (w : Nat) (c : Cmd t) :
    cmd t (fields w c) = Tape.read w t (Tape.write w c) := by
  have endSlot (i : Fin (t+1)) : (Tape.takeSlot t (Tape.slot i)).1 = i := by
    simpa using congrArg Prod.fst (Tape.get i [])
  have ix (i : Fin (t+1)) : index t i.val = i := dite_eq_left i.isLt
  cases c with
  | leaf | join => rfl
  | one u => cases u <;>
      simp only [cmd,fields,Tape.read,Tape.write,ix,endSlot,Tape.get] <;> rw [length_word]

inductive Phase where
  | scan (x back : Word)
  | undo (x back : Word)
  | first (x : Word)
  | second (more : Bool) (x : Word)
  | edit (x : Word)
  | mask (x : Word)
  | allow (r : Bool) (x : Word)
  | slot (d : Bool) (i : Nat) (x : Word)
  | left (r a : Bool) (i : Nat) (x : Word)
  | right (r a : Bool) (i j : Nat) (x : Word)
  | done (op : Op)
  deriving DecidableEq, Repr

abbrev State := Lookup.Tape × Phase

def step (s : State) : Option State :=
  match s.2,s.1 with
  | .scan x y,some c::s => some (s,.scan (c::x) (c::y))
  | .scan x y,none::s => some (none::s,.undo x y)
  | .undo x (c::y),s => some (some c::s,.undo x y)
  | .undo x [],s => some (s,.first x)
  | .first (u::x),s => some (s,.second u x)
  | .second false [u],s => some (s,.done (if u then .join else .leaf))
  | .second true (u::x),s => some (s,if u then .mask x else .edit x)
  | .edit (d::x),s => some (s,.slot d 0 x)
  | .mask (r::x),s => some (s,.allow r x)
  | .allow r (a::x),s => some (s,.left r a 0 x)
  | .slot d i (true::x),s => some (s,.slot d (i+1) x)
  | .slot d i [false],s => some (s,.done (.edit d i))
  | .left r a i (true::x),s => some (s,.left r a (i+1) x)
  | .left r a i (false::x),s => some (s,.right r a i 0 x)
  | .right r a i j (true::x),s => some (s,.right r a i (j+1) x)
  | .right r a i j (false::x),s => some (s,.done (.edge r a i j x))
  | _,_ => none

def bits : Phase → Nat
  | .scan x y | .undo x y => x.length+y.length
  | .first x | .second _ x | .edit x | .mask x | .allow _ x => x.length
  | .slot _ i x | .left _ _ i x => i+x.length
  | .right _ _ i j x | .done (.edge _ _ i j x) => i+j+x.length
  | .done (.edit _ i) => i
  | .done _ => 0

def cells (s : State) := 6+2*s.1.length+bits s.2

theorem growth (s z : State) (e : step s = some z) : cells z ≤ cells s + 1 := by
  obtain ⟨s,p⟩ := s
  simp only [step] at e
  split at e <;> repeat' split at e
  all_goals first | contradiction | (cases e; subst_vars; simp only [cells,bits,List.length_cons,List.length_nil, *]; omega)

private theorem scan (s : Lookup.Tape) (x y : Word) :
    Run step (x.map some ++ none::s,.scan y y) (x.length+1)
      (none::s,.undo (x.reverse++y) (x.reverse++y)) := by
  induction x generalizing y with
  | nil => exact .one rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

private theorem undo (s : Lookup.Tape) (x y : Word) :
    Run step (s,.undo x y) (y.length+1) (y.reverse.map some ++ s,.first x) := by
  induction y generalizing s with
  | nil => exact .one rfl
  | cons b y ih =>
    rw [List.reverse_cons,List.map_append,List.append_assoc]
    exact .next rfl (ih _)

private theorem load (s : Lookup.Tape) (x : Word) :
    Run step (Lookup.frame x ++ s,.scan [] []) (2*x.length+2)
      (Lookup.frame x ++ s,.first x) := by
  have r := scan s x.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at r
  rw [Lookup.frame,List.append_assoc,List.singleton_append,
    show 2*x.length+2 = x.length+1+(x.length+1) by omega]
  exact r.append (undo _ _ _)

private theorem slot (s : Lookup.Tape) (d : Bool) (i k : Nat) :
    Run step (s,.slot d k (Packet.unary i)) (i+1) (s,.done (.edit d (k+i))) := by
  induction i generalizing k with
  | zero => exact .one rfl
  | succ i ih =>
    rw [show k+(i+1) = k+1+i by omega]
    exact .next rfl (ih _)

private theorem left (s : Lookup.Tape) (r a : Bool) (i k : Nat) (x : Word) :
    Run step (s,.left r a k (Packet.unary i ++ x)) (i+1) (s,.right r a (k+i) 0 x) := by
  induction i generalizing k with
  | zero => exact .one rfl
  | succ i ih =>
    rw [show k+(i+1) = k+1+i by omega]
    exact .next rfl (ih _)

private theorem right (s : Lookup.Tape) (r a : Bool) (i j k : Nat) (x : Word) :
    Run step (s,.right r a i k (Packet.unary j ++ x)) (j+1)
      (s,.done (.edge r a i (k+j) x)) := by
  induction j generalizing k with
  | zero => exact .one rfl
  | succ j ih =>
    rw [show k+(j+1) = k+1+j by omega]
    exact .next rfl (ih _)

private theorem parse (w : Nat) (s : Lookup.Tape) (c : Cmd t) :
    ∃ n, n ≤ (Tape.write w c).length ∧
      Run step (s,.first (Tape.write w c)) n (s,.done (fields w c)) := by
  cases c with
  | leaf | join => exact ⟨2,Nat.le_refl _,.next rfl (.one rfl)⟩
  | one u =>
    cases u with
    | add i | drop i =>
      have e (d : Bool) := slot s d i.val 0
      simp only [Nat.zero_add] at e
      refine ⟨i.val+1+1+1+1,?_,.next rfl (.next rfl (.next rfl (e _)))⟩
      simp [Tape.write,Tape.slot,Packet.unary]
    | edge i j r a v =>
      let x := word (BitVec.ofInt (w+1) v)
      have l := left s r a i.val 0 (Tape.slot j ++ x)
      have q := right s r a i.val j.val 0 x
      rw [Nat.zero_add] at l q
      refine ⟨_,?_,.next rfl (.next rfl (.next rfl (.next rfl (l.append q))))⟩
      simp only [Tape.write,Tape.slot,Packet.unary,List.length_append,List.length_replicate,
        List.length_cons,List.length_nil]
      omega

def start (s : Lookup.Tape) : State := (s,.scan [] [])
def finish (s : Lookup.Tape) (o : Op) : State := (s,.done o)
def time (C : Nat) := 3*C+2
def space (C : Nat) := 6+2*C+time C

theorem pass (w : Nat) (cs : List (Cmd t)) (C : Nat) (live : cs ≠ [])
    (fit : (Trial.Cursor.file w cs).length ≤ C) (exactCode : Commit.exactCode w cs) :
    let s := Trial.Cursor.file w cs
    ∃ n o, cmd t o = cs.headD .leaf ∧ n ≤ time C ∧
      Span step cells (space C) (start s) n (finish s o) := by
  intro s
  cases cs with
  | nil => contradiction
  | cons c cs =>
    have eq : s = Lookup.frame (Tape.write w c) ++ Trial.Cursor.file w cs := by
      simp only [s,Trial.Cursor.file,List.map_cons,Lookup.encode,List.flatMap_cons]
    change s.length ≤ C at fit
    have len : (Tape.write w c).length ≤ C := by
      rw [eq,Lookup.frame,List.length_append,List.length_append,List.length_map,
        List.length_reverse] at fit
      omega
    obtain ⟨n,le,r⟩ := parse w s c
    have b := load (Trial.Cursor.file w cs) (Tape.write w c)
    rw [← eq] at b
    have small : 2*(Tape.write w c).length+2+n ≤ time C := by unfold time; omega
    refine ⟨_,fields w c,?_,small,(b.append r).span growth ?_⟩
    · simp only [Commit.exactCode,Trial.Cursor.file,Tape.view,Tape.unframe,
        List.map_cons,List.cons.injEq] at exactCode
      exact (meaning w c).trans exactCode.1
    · simp only [cells,space,bits,List.length_nil]; omega

end URMBitRun.Graph.Opcode

#print axioms URMBitRun.Graph.Opcode.meaning
#print axioms URMBitRun.Graph.Opcode.step
#print axioms URMBitRun.Graph.Opcode.growth
#print axioms URMBitRun.Graph.Opcode.pass
