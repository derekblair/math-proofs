import URMPostorderGraphOwners

/-!
Turn reverse claim blocks into a flat, trimmed preorder. Each pending
subtree has one flag but occupies no separate file. Its code is already
on the output. A leaf address is a unary index into the parked columns.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Trim
open URMSeparator
open Trial (Word)

abbrev File := List (Option Bool)

def live : Shape Nat → Bool
  | .nil => false
  | _ => true

def code : Shape Nat → File
  | .nil => []
  | .edge i => List.replicate i (some true) ++ [some false]
  | .fork l r => none :: (code l ++ code r)

def link (x y : Bool) (o : File) : File := if x && y then none::o else o

theorem live_branch (x y : Shape Nat) :
    live (Shape.branch x y) = (live x || live y) := by
  cases x <;> cases y <;> rfl

theorem code_branch (x y : Shape Nat) (o : File) :
    code (Shape.branch x y) ++ o =
      link (live x) (live y) (code x ++ (code y ++ o)) := by
  cases x <;> cases y <;> simp [Shape.branch,code,live,link,List.append_assoc]

inductive Mode where
  | scan (hit : Bool) (u : Word)
  | right (hit left : Bool) (u : Word)
  | attach (hit children : Bool) (u : Word)
  | turn (u v : Word) (k : Nat)
  | emit (v : Word) (k : Nat) (seen : Bool)
  | ticks (v : Word) (k spare : Nat) (seen : Bool)
  | back (v : Word) (k spare : Nat) (seen : Bool)
  | done

structure State where
  pc : Mode
  input : Mask.Tape
  flags : Word
  out : File
  sep : Bool := false

def start (i : Mask.Tape) : State := ⟨.scan false [],i,[],[],false⟩
def finish (o : File) : State := ⟨.done,[],[],o,false⟩

def step : State → Option State
  | ⟨.scan a u,.row b::t,f,o,z⟩ => some ⟨.scan (b || a) (b::u),t,f,o,z⟩
  | ⟨.scan a u,.head false::t,f,o,z⟩ => some ⟨.attach a false u,t,f,o,z⟩
  | ⟨.scan a u,.head true::t,l::f,o,z⟩ => some ⟨.right a l u,t,f,o,z⟩
  | ⟨.right a l u,t,r::f,o,z⟩ => some ⟨.attach a (l || r) u,t,f,link l r o,z⟩
  | ⟨.attach a b u,t,f,o,_⟩ => some ⟨.turn u [] 0,t,(a || b)::f,o,a && b⟩
  | ⟨.turn (b::u) v k,t,f,o,z⟩ => some ⟨.turn u (b::v) (k+1),t,f,o,z⟩
  | ⟨.turn [] v k,t,f,o,z⟩ => some ⟨.emit v k false,t,f,o,z⟩
  | ⟨.emit (false::v) (k+1) a,t,f,o,z⟩ => some ⟨.emit v k a,t,f,o,z⟩
  | ⟨.emit (true::v) (k+1) a,t,f,o,z⟩ => some ⟨.ticks v k 0 a,t,f,some false::o,z⟩
  | ⟨.ticks v (k+1) j a,t,f,o,z⟩ => some ⟨.ticks v k (j+1) a,t,f,some true::o,z⟩
  | ⟨.ticks v 0 j a,t,f,o,z⟩ => some ⟨.back v 0 j a,t,f,o,z⟩
  | ⟨.back v k (j+1) a,t,f,o,z⟩ => some ⟨.back v (k+1) j a,t,f,o,z⟩
  | ⟨.back v k 0 a,t,f,o,z⟩ => some ⟨.emit v k true,t,f,link true a o,z⟩
  | ⟨.emit [] 0 _,t,f,o,z⟩ => some ⟨.scan false [],t,f,link true z o,false⟩
  | ⟨.scan false [],[],_::f,o,z⟩ => some ⟨.done,[],f,o,z⟩
  | _ => none

/-- Two bits per symbol. Three extra cells cover control, including a deferred join. -/
def size : Mode → Nat
  | .scan _ u | .right _ _ u => u.length
  | .attach _ _ u => u.length+1
  | .turn u v k => u.length+v.length+k
  | .emit v k _ => v.length+k
  | .ticks v k j _ | .back v k j _ => v.length+k+j
  | .done => 0

def cells (s : State) :=
  size s.pc + s.input.length + s.flags.length + s.out.length + 3

theorem growth (s t : State) (e : step s = some t) : cells t ≤ cells s+1 := by
  unfold step at e
  split at e <;> cases e <;> simp only [cells,size,link]
  all_goals repeat' split
  all_goals (try simp only [List.length_cons,List.length_nil])
  all_goals omega

end URMBitRun.Graph.Trim

#print axioms URMBitRun.Graph.Trim.live_branch
#print axioms URMBitRun.Graph.Trim.code_branch
#print axioms URMBitRun.Graph.Trim.step
#print axioms URMBitRun.Graph.Trim.growth
