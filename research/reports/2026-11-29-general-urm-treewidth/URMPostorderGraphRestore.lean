import URMPostorderGraphPlanner

/-!
Discard the accepted unary guess and the root backup. Separate the
endpoint tracks by two turns and reconnect the parked fields. The bag
stack is carried unchanged. No interpretation of a name or a row.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Restore
open Trial (Word)
open Links (Tape)
variable {p w : Nat}

inductive Mode where
  | erase (guess : Nat) (backup : Frame.Item) (edges : Tape)
  | turn (edges via : Tape)
  | split (via : Tape) (x y : Word)
  | done (x y : Word)

def advance : Mode → Option Mode
  | .erase (k+1) x i => some (.erase k x i)
  | .erase 0 ⟨n+1,t⟩ i => some (.erase 0 ⟨n,t⟩ i)
  | .erase 0 ⟨0,_::t⟩ i => some (.erase 0 ⟨0,t⟩ i)
  | .erase 0 ⟨0,[]⟩ i => some (.turn i [])
  | .turn (z::i) v => some (.turn i (z::v))
  | .turn [] v => some (.split v [] [])
  | .split ((a,b)::v) x y => some (.split v (a::x) (b::y))
  | .split [] x y => some (.done x y)
  | .done .. => none

def size : Mode → Nat
  | .erase j x t => j+x.size+2*t.length
  | .turn t v => 2*(t.length+v.length)
  | .split v x y => 2*v.length+x.length+y.length
  | .done x y => x.length+y.length

theorem conserve (s t : Mode) (e : advance s = some t) : size t ≤ size s := by
  fun_cases advance s <;> cases e <;> simp [size,Frame.Item.size] <;> omega

private theorem erase (j : Nat) (x : Frame.Item) (i : Tape) :
    Run advance (.erase j x i) (j+x.size+1) (.turn i []) := by
  induction j with
  | succ j ih => rw [Nat.succ_add]; exact .next rfl ih
  | zero =>
    obtain ⟨n,t⟩ := x
    simp only [Nat.zero_add,Frame.Item.size]
    induction n with
    | succ n ih => rw [Nat.succ_add]; exact .next rfl ih
    | zero =>
      rw [Nat.zero_add]
      induction t with
      | nil => exact .one rfl
      | cons a t ih => exact .next rfl ih

private theorem turn (i v : Tape) :
    Run advance (.turn i v) (i.length+1) (.split (i.reverse++v) [] []) := by
  induction i generalizing v with
  | nil => exact .one rfl
  | cons a i ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

private theorem separate (v : Tape) (x y : Word) :
    Run advance (.split v x y) (v.length+1)
      (.done (v.reverse.unzip.1++x) (v.reverse.unzip.2++y)) := by
  induction v generalizing x y with
  | nil => exact .one rfl
  | cons a v ih =>
    obtain ⟨a,b⟩ := a
    simp only [List.reverse_cons,List.unzip_eq_map,List.map_append,List.append_assoc,List.length_cons] at ih ⊢
    exact .next rfl (ih _ _)

structure State where
  park : First.Park
  width : Nat
  rows : Nat
  out : Frame.Stack
  pc : Mode

def step (s : State) := (advance s.pc).map fun t => {s with pc := t}
def cells (s : State) := s.park.cells+s.width+s.rows+s.out.length+size s.pc+1

def start (a : First.Park) (c : Agenda.Context) (x : Frame.Item) (o : Frame.Stack) : State :=
  ⟨a,c.width,c.rows,o,.erase c.guess x c.edges⟩

def packetState (s : State) (x y : Word) : Release.State :=
  ⟨s.park.tail,[],s.width,0,s.park.width,s.rows,s.park.stride,
    x,y,s.park.required,s.park.allowed,s.park.score⟩

def finish (es : List (Row p w)) (tail : Word) (o : Frame.Stack) : State :=
  ⟨First.parked es tail,p,es.length,o,.done (columns es).x (columns es).y⟩

theorem restored (es : List (Row p w)) (tail : Word) (o : Frame.Stack) :
    packetState (finish es tail o) (columns es).x (columns es).y = Release.start es tail := rfl

def time (j d m p : Nat) := j+d+d*p+2*(m*p)+3

theorem pass (es : List (Row p w)) (tail : Word) (j : Nat) (o : Frame.Stack) :
    let U := Labels.labels es
    let s := start (First.parked es tail) (Descent.context es j) (Frame.item U) o
    Span step cells (cells s) s (time j U.length es.length p) (finish es tail o) := by
  intro U s
  let i := Weave.endpoints es
  have a := erase j (Frame.item U) i
  have b := turn i []
  have c := separate i.reverse [] []
  rw [List.append_nil] at b
  rw [List.length_reverse,List.reverse_reverse,List.append_nil,List.append_nil,
    show i.unzip = _ from (Probe.layout es).1] at c
  have r := (a.append b).append c
  rw [Frame.Item.size,Frame.item,Dict.length_file,show i.length = es.length*p from
    Query.tape_length es] at r
  rw [show time j U.length es.length p =
    j+(U.length+U.length*p)+1+(es.length*p+1)+(es.length*p+1) by unfold time; omega]
  have lift {u v : Mode} {n : Nat} (h : Run advance u n v) (l : size u ≤ size s.pc) :
      Span step cells (cells s) {s with pc := u} n {s with pc := v} := by
    induction h with
    | nil => exact .stop (by simp only [cells]; omega)
    | next e _ ih =>
      exact .next (by simp only [cells]; omega) (by simp only [step,e,Option.map_some])
        (ih (Nat.le_trans (conserve _ _ e) l))
  exact lift r (Nat.le_refl _)

end URMBitRun.Graph.Restore

#print axioms URMBitRun.Graph.Restore.advance
#print axioms URMBitRun.Graph.Restore.conserve
#print axioms URMBitRun.Graph.Restore.restored
#print axioms URMBitRun.Graph.Restore.pass
