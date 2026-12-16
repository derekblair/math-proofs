import MathProofs.PolyspacePoset.SerialControl

/-! Fixed alphabet for the interpreter. Each ordinary transition sees
only the heads of four stacks and a three-valued signal. The only
external operation exchanges the argument stack for a new spool.
In particular a return never concatenates two strings in one step. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

inductive Op
  | set (b : Bool)
  | right
  | left
  | read
  | nand
  | write
  | fork
  | other
  | join
  | arg (b : Bool)
  | request
  deriving DecidableEq

def symbol : Op → Fin 16
  | .set false => 0
  | .set true => 1
  | .right => 2
  | .left => 3
  | .read => 4
  | .nand => 5
  | .write => 6
  | .fork => 7
  | .other => 8
  | .join => 9
  | .arg false => 10
  | .arg true => 11
  | .request => 12

def unsymbol (i : Fin 16) : Op :=
  match i.val with
  | 0 => .set false
  | 1 => .set true
  | 2 => .right
  | 3 => .left
  | 4 => .read
  | 5 => .nand
  | 6 => .write
  | 7 => .fork
  | 8 => .other
  | 9 => .join
  | 10 => .arg false
  | 11 => .arg true
  | _ => .request

theorem symbol_ok (o : Op) : unsymbol (symbol o) = o := by
  cases o with
  | set b | arg b => cases b <;> rfl
  | _ => rfl

abbrev Script := List Op

inductive Signal
  | live (flag : Bool)
  | skip
  deriving DecidableEq

structure Heads where
  todo : Script
  spool : Script
  past : Strip
  data : Strip
  mode : Signal
  deriving DecidableEq

/-- One slot for each stack symbol. The two instruction stacks use
four bits per slot. Two bits suffice for the signal. -/
def slots (s : Heads) := s.todo.length+s.spool.length+s.past.length+s.data.length

def bitsUsed (s : Heads) :=
  4*(s.todo.length+s.spool.length)+s.past.length+s.data.length+2

theorem bits_used (s : Heads) : bitsUsed s ≤ 4*slots s+2 := by
  unfold bitsUsed slots
  omega

def active (c : Script) (l r : Strip) (b : Bool) : Heads := ⟨c,[],l,r,.live b⟩
def ready (c : Script) (r : Strip) := active c [] r false
def ignoring (c : Script) (l r : Strip) : Heads := ⟨c,[],l,r,.skip⟩
def feeding (c w : Script) (r : Strip) : Heads := ⟨c,w,[],r,.live false⟩

/-- During a skip the past stack is available as a bracket counter.
An unselected request is never passed to the generator. -/
def discard (c : Script) (l r : Strip) : Op → Heads
  | .fork => ignoring c (false::l) r
  | .other => if l.isEmpty then ready c r else ignoring c l r
  | .join => match l with
    | [] => ready c r
    | _::t => ignoring c t r
  | _ => ignoring c l r

def act (f : Strip → Script) (c : Script) (l r : Strip) (b : Bool) : Op → Heads
  | .set v => active c l r v
  | .right => active c (r.headD false :: l) r.tail b
  | .left => active c l.tail (l.headD false :: r) b
  | .read => active c l r (r.headD false)
  | .nand => active c l r (!(b && r.headD false))
  | .write => active c l (b::r.tail) false
  | .fork => if b then ready c r else ignoring c l r
  | .other => ignoring c l r
  | .join => ready c r
  | .arg v => active c (v::l) r b
  | .request => feeding c (f l) r

def move (f : Strip → Script) : Heads → Heads
  | ⟨c,o::w,l,r,b⟩ => ⟨o::c,w,l,r,b⟩
  | ⟨[],[],l,r,b⟩ => ⟨[],[],l,r,b⟩
  | ⟨o::c,[],l,r,.skip⟩ => discard c l r o
  | ⟨o::c,[],l,r,.live b⟩ => act f c l r b o

def port : Heads → Option Strip
  | ⟨.request::_,[],l,_,.live _⟩ => some l
  | _ => none

theorem ordinary {s : Heads} (h : port s = none) (f g : Strip → Script) :
    move f s = move g s := by
  rcases s with ⟨_|⟨o,c⟩,_|⟨i,w⟩,l,r,_|_⟩ <;> try rfl
  cases o <;> first | rfl | contradiction

theorem halt (f : Strip → Script) (r : Strip) : move f (ready [] r) = ready [] r := rfl

end PolyspacePoset.Store.Physical
