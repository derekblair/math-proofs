import URMPostorderGraphDictionary

/-!
Move the top name of one dictionary-format tape onto another through
a turn stack. Both tapes hold names as the dictionary does: every bit
doubled, low bit on top. A unary clock of $p$ marks delimits one name
on the source tape, which may hold many. The pop phase reverses the
name onto the turn stack; the push phase reverses it again onto the
target, so the low bit is on top again. Loading a register from the
dictionary and storing it back are the two orientations. Nothing else
on either tape moves. A source shorter than the clock stalls.
-/
namespace URMBitRun.Graph.Cursor
open Trial URMSeparator
variable {p : Nat}

abbrev Tape := Probe.Tape

inductive Mode where
  | pop | push | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  clock : Nat
  src : Tape
  via : Tape
  to : Tape
  deriving DecidableEq, Repr

def start (p : Nat) (a b : Tape) : State := ⟨.pop,p,a,[],b⟩

def finish (a b : Tape) : State := ⟨.done,0,a,[],b⟩

def step (s : State) : Option State :=
  match s with
  | ⟨.pop,c+1,(x,_)::xs,via,to⟩ => some ⟨.pop,c,xs,(x,x)::via,to⟩
  | ⟨.pop,_+1,[],_,_⟩ => none
  | ⟨.pop,0,src,via,to⟩ => some ⟨.push,0,src,via,to⟩
  | ⟨.push,c,src,(x,_)::via,to⟩ => some ⟨.push,c,src,via,(x,x)::to⟩
  | ⟨.push,c,src,[],to⟩ => some ⟨.done,c,src,[],to⟩
  | ⟨.done,_,_,_,_⟩ => none

/-- One mark per remaining clock step, two bits per tape symbol and two mode bits. -/
def cells (s : State) := s.clock + 2*(s.src.length + s.via.length + s.to.length) + 2

def time (p : Nat) := 2*p+2

theorem halt (a b : Tape) : step (finish a b) = none := rfl

theorem conserve (s t : State) (e : step s = some t) : cells t ≤ cells s := by
  obtain ⟨pc,c,f,v,to⟩ := s
  cases pc with
  | done =>
    have h : step ⟨Mode.done,c,f,v,to⟩ = none := rfl
    rw [h] at e
    cases e
  | pop =>
    cases c with
    | zero =>
      have h : step ⟨Mode.pop,0,f,v,to⟩ = some ⟨Mode.push,0,f,v,to⟩ := rfl
      rw [h] at e
      cases e
      simp only [cells]
      omega
    | succ c =>
      cases f with
      | nil =>
        have h : step ⟨Mode.pop,c+1,[],v,to⟩ = none := rfl
        rw [h] at e
        cases e
      | cons x xs =>
        obtain ⟨a,b⟩ := x
        have h : step ⟨Mode.pop,c+1,(a,b) :: xs,v,to⟩ = some ⟨Mode.pop,c,xs,(a,a) :: v,to⟩ := rfl
        rw [h] at e
        cases e
        simp only [cells,List.length_cons]
        omega
  | push =>
    cases v with
    | nil =>
      have h : step ⟨Mode.push,c,f,[],to⟩ = some ⟨Mode.done,c,f,[],to⟩ := rfl
      rw [h] at e
      cases e
      simp only [cells]
      omega
    | cons x xs =>
      obtain ⟨a,b⟩ := x
      have h : step ⟨Mode.push,c,f,(a,b) :: xs,to⟩ = some ⟨Mode.push,c,f,xs,(a,a) :: to⟩ := rfl
      rw [h] at e
      cases e
      simp only [cells,List.length_cons]
      omega

theorem retime {n k : Nat} {s u : State} (h : Run step s n u) (e : n = k) :
    Run step s k u := e ▸ h

theorem Span.retime {K n k : Nat} {s u : State} (h : Span step cells K s n u) (e : n = k) :
    Span step cells K s k u := e ▸ h

/-- Pop the first doubled word onto the turn stack. It ends high bit on top. -/
private theorem pops (u : Word) (a b v : Tape) :
    Run step ⟨.pop,u.length,u.map Dict.copy ++ a,v,b⟩ (u.length+1)
      ⟨.push,0,a,u.reverse.map Dict.copy ++ v,b⟩ := by
  induction u generalizing v with
  | nil =>
    rw [List.map_nil,List.nil_append,List.reverse_nil]
    exact .one rfl
  | cons x u ih =>
    have end_eq : ((u.reverse ++ [x]).map Dict.copy ++ v : Tape) =
        u.reverse.map Dict.copy ++ (x,x) :: v := by
      simp [List.map_append,List.map_cons,Dict.copy]
    rw [List.length_cons,List.reverse_cons,show u.length+1+1 = (u.length+1)+1 by omega,end_eq]
    exact .next rfl (ih ((x,x) :: v))

/-- Push the whole turn stack onto the target. Each symbol keeps only its
first component, so the low bit returns to the top. -/
private theorem pushes (w : Tape) (a b : Tape) :
    Run step ⟨.push,0,a,w,b⟩ (w.length+1)
      ⟨.done,0,a,[],(w.map (fun z : Bool × Bool => (z.1,z.1))).reverse ++ b⟩ := by
  induction w generalizing b with
  | nil =>
    simp only [List.map_nil,List.reverse_nil,List.nil_append]
    exact .one rfl
  | cons x w ih =>
    obtain ⟨a',b'⟩ := x
    have h : step ⟨.push,0,a,(a',b') :: w,b⟩ = some ⟨.push,0,a,w,(a',a') :: b⟩ := rfl
    have end_eq : (((a',b') :: w).map (fun z : Bool × Bool => (z.1,z.1))).reverse ++ b =
        (w.map (fun z : Bool × Bool => (z.1,z.1))).reverse ++ (a',a') :: b := by
      simp
    rw [List.length_cons,end_eq,show w.length+1+1 = (w.length+1)+1 by omega]
    exact .next h (ih ((a',a') :: b))

/-- Move the top name of the source onto the target in exactly two
steps per bit and two mode changes. -/
theorem run (u : Word) (a b : Tape) :
    Run step (start u.length (u.map Dict.copy ++ a) b) (time u.length)
      (finish a (u.map Dict.copy ++ b)) := by
  have turn : ((u.reverse.map Dict.copy).map (fun z : Bool × Bool => (z.1,z.1))).reverse =
      u.map Dict.copy := by
    rw [List.map_map,show (fun z : Bool × Bool => (z.1,z.1)) ∘ Dict.copy = Dict.copy from rfl,
      List.map_reverse,List.reverse_reverse]
  have p := pops u a b []
  rw [List.append_nil] at p
  have both := p.append (pushes (u.reverse.map Dict.copy) a b)
  rw [turn,List.length_map,List.length_reverse] at both
  unfold time finish start
  exact retime both (by omega)

theorem bounded {x y : State} {n : Nat} (r : Run step x n y) (le : cells x ≤ K) :
    Span step cells K x n y := by
  induction r with
  | nil => exact .stop le
  | next e _ ih => exact .next le e (ih (Nat.le_trans (conserve _ _ e) le))

theorem file_cons (x : BitVec p) (ds : List (BitVec p)) :
    Dict.file (x :: ds) = Dict.entry x ++ Dict.file ds := List.flatMap_cons

/-- Load the top name of a dictionary tape into an empty register.
The rest of the tape and the target are untouched. -/
theorem take (x : BitVec p) (ds : List (BitVec p)) (b : Tape) :
    Run step (start p (Dict.file (x :: ds)) b) (time p)
      (finish (Dict.file ds) (Dict.entry x ++ b)) := by
  have h := run (word x) (Dict.file ds) b
  rw [show (word x).length = p from length_word x] at h
  rw [file_cons, show Dict.entry x = (word x).map Dict.copy from rfl]
  exact h

/-- Store a register back on top of a dictionary tape. -/
theorem give (x : BitVec p) (ds : List (BitVec p)) (a : Tape) :
    Run step (start p (Dict.entry x ++ a) (Dict.file ds)) (time p)
      (finish a (Dict.file (x :: ds))) := by
  have h := run (word x) a (Dict.file ds)
  rw [show (word x).length = p from length_word x] at h
  rw [file_cons, show Dict.entry x = (word x).map Dict.copy from rfl]
  exact h

/-- A source shorter than the clock stalls after moving the symbols it has. -/
theorem stall (c : Nat) (v b : Tape) :
    Run step ⟨.pop,c+1,[],v,b⟩ 0 ⟨.pop,c+1,[],v,b⟩ ∧ step ⟨.pop,c+1,[],v,b⟩ = none :=
  ⟨.nil _, rfl⟩

theorem start_cells (p : Nat) (a b : Tape) : cells (start p a b) = p + 2*(a.length + b.length) + 2 := by
  simp only [cells,start,List.length_nil]
  omega

/-- The peak is the start: the clock drains while the name is in flight. -/
theorem span (u : Word) (a b : Tape) :
    Span step cells (cells (start u.length (u.map Dict.copy ++ a) b))
      (start u.length (u.map Dict.copy ++ a) b) (time u.length)
      (finish a (u.map Dict.copy ++ b)) :=
  bounded (run u a b) (Nat.le_refl _)

end URMBitRun.Graph.Cursor

#print axioms URMBitRun.Graph.Cursor.step
#print axioms URMBitRun.Graph.Cursor.conserve
#print axioms URMBitRun.Graph.Cursor.run
#print axioms URMBitRun.Graph.Cursor.span
#print axioms URMBitRun.Graph.Cursor.take
#print axioms URMBitRun.Graph.Cursor.give
#print axioms URMBitRun.Graph.Cursor.stall
