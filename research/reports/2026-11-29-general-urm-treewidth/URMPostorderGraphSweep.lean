import URMPostorderGraphQuery
import URMPostorderGraphCursor

/-!
Enumerate two dictionary-format name tapes and answer the directed
query for every ordered pair of names. The left dictionary is consumed
once: each name is loaded into the left register and then parked on an
exhausted tape. For every left name the right dictionary is consumed
onto a parked tape: each name is taken into the right register, the
query pass asks the pair, the answer leaves on a bit stack, and the
name is parked. The right dictionary is then restored name by name.
The answers are produced in row-major order. Finally the left
dictionary is recalled from the exhausted tape, so both dictionaries
are restored.

The unary clock of $p$ marks is never consumed. Each popped symbol
parks one mark on a spent stack and each pushed symbol returns it, so
the clock is rearmed at the end of every move. Name counts are unary
marks too: the count of a source tape drops at the handover of a move
and the mark is carried by the name in flight until it is stored, when
the target count rises. Five count stacks hold $d+d'$ marks in all, so
zero-bit names are enumerated as well. Every cursor move conserves
storage. The query formation and restoration trade the two registers
for the query word, and only the answer bits accumulate. The peak is
therefore the halt.
-/
set_option autoImplicit false

namespace URMBitRun.Graph.Sweep
open Trial URMSeparator
variable {p w : Nat}

abbrev Tape := Probe.Tape

/-- Each pushed symbol keeps only its first component. -/
def keep (z : Bool × Bool) : Bool × Bool := (z.1,z.1)

/-- Each restored symbol contributes its second component to the right register. -/
def other (z : Bool × Bool) : Bool × Bool := (z.2,z.2)

/-- The probe is parked while no pair is being asked. -/
def park (q : Probe.State) : Probe.State := {q with pc := .done, seen := false}

/-- The probe is launched on the formed query word. -/
def launch (q : Probe.State) : Probe.State := {q with pc := .row, seen := false}

inductive Role where
  | load | take | park | drop | return | recall
  deriving DecidableEq, Repr

inductive Mode where
  | pop (r : Role) | push (r : Role) | form | ask | back | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  clock : Nat
  spent : Nat
  left : Nat
  right : Nat
  held : Nat
  parked : Nat
  carry : Nat
  a : Tape
  b : Tape
  f : Tape
  e : Tape
  via : Tape
  l : Tape
  r : Tape
  probe : Probe.State
  out : List Bool
  deriving DecidableEq, Repr

def step (s : State) : Option State :=
  match s with
  | ⟨.pop .load, c, k, 0, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ =>
      some ⟨.pop .recall, c, k, 0, nb, ne, np, g, a, b, f, e, v, l, r, park q, o⟩
  | ⟨.pop .take, c, k, na, 0, ne, np, g, a, b, f, e, v, l, r, q, o⟩ =>
      some ⟨.pop .drop, c, k, na, 0, ne, np, g, a, b, f, e, v, l, r, park q, o⟩
  | ⟨.pop .return, c, k, na, nb, ne, 0, g, a, b, f, e, v, l, r, q, o⟩ =>
      some ⟨.pop .load, c, k, na, nb, ne, 0, g, a, b, f, e, v, l, r, park q, o⟩
  | ⟨.pop .recall, c, k, na, nb, 0, np, g, a, b, f, e, v, l, r, q, o⟩ =>
      some ⟨.done, c, k, na, nb, 0, np, g, a, b, f, e, v, l, r, park q, o⟩
  | ⟨.pop .load, 0, k, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ =>
      some ⟨.push .load, 0, k, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩
  | ⟨.pop .take, 0, k, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ =>
      some ⟨.push .take, 0, k, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩
  | ⟨.pop .park, 0, k, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ =>
      some ⟨.push .park, 0, k, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩
  | ⟨.pop .drop, 0, k, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ =>
      some ⟨.push .drop, 0, k, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩
  | ⟨.pop .return, 0, k, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ =>
      some ⟨.push .return, 0, k, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩
  | ⟨.pop .recall, 0, k, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ =>
      some ⟨.push .recall, 0, k, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩
  | ⟨.pop .load, c+1, k, na, nb, ne, np, g, (x,_)::a, b, f, e, v, l, r, q, o⟩ =>
      some ⟨.pop .load, c, k+1, na, nb, ne, np, g, a, b, f, e, (x,x)::v, l, r, q, o⟩
  | ⟨.pop .take, c+1, k, na, nb, ne, np, g, a, (y,_)::b, f, e, v, l, r, q, o⟩ =>
      some ⟨.pop .take, c, k+1, na, nb, ne, np, g, a, b, f, e, (y,y)::v, l, r, q, o⟩
  | ⟨.pop .park, c+1, k, na, nb, ne, np, g, a, b, f, e, v, l, (y,_)::r, q, o⟩ =>
      some ⟨.pop .park, c, k+1, na, nb, ne, np, g, a, b, f, e, (y,y)::v, l, r, q, o⟩
  | ⟨.pop .drop, c+1, k, na, nb, ne, np, g, a, b, f, e, v, (x,_)::l, r, q, o⟩ =>
      some ⟨.pop .drop, c, k+1, na, nb, ne, np, g, a, b, f, e, (x,x)::v, l, r, q, o⟩
  | ⟨.pop .return, c+1, k, na, nb, ne, np, g, a, b, (y,_)::f, e, v, l, r, q, o⟩ =>
      some ⟨.pop .return, c, k+1, na, nb, ne, np, g, a, b, f, e, (y,y)::v, l, r, q, o⟩
  | ⟨.pop .recall, c+1, k, na, nb, ne, np, g, a, b, f, (x,_)::e, v, l, r, q, o⟩ =>
      some ⟨.pop .recall, c, k+1, na, nb, ne, np, g, a, b, f, e, (x,x)::v, l, r, q, o⟩
  | ⟨.push .load, c, k+1, na, nb, ne, np, g, a, b, f, e, (x,_)::v, l, r, q, o⟩ =>
      some ⟨.push .load, c+1, k, na, nb, ne, np, g, a, b, f, e, v, (x,x)::l, r, q, o⟩
  | ⟨.push .take, c, k+1, na, nb, ne, np, g, a, b, f, e, (y,_)::v, l, r, q, o⟩ =>
      some ⟨.push .take, c+1, k, na, nb, ne, np, g, a, b, f, e, v, l, (y,y)::r, q, o⟩
  | ⟨.push .park, c, k+1, na, nb, ne, np, g, a, b, f, e, (y,_)::v, l, r, q, o⟩ =>
      some ⟨.push .park, c+1, k, na, nb, ne, np, g, a, b, (y,y)::f, e, v, l, r, q, o⟩
  | ⟨.push .drop, c, k+1, na, nb, ne, np, g, a, b, f, e, (x,_)::v, l, r, q, o⟩ =>
      some ⟨.push .drop, c+1, k, na, nb, ne, np, g, a, b, f, (x,x)::e, v, l, r, q, o⟩
  | ⟨.push .return, c, k+1, na, nb, ne, np, g, a, b, f, e, (y,_)::v, l, r, q, o⟩ =>
      some ⟨.push .return, c+1, k, na, nb, ne, np, g, a, (y,y)::b, f, e, v, l, r, q, o⟩
  | ⟨.push .recall, c, k+1, na, nb, ne, np, g, a, b, f, e, (x,_)::v, l, r, q, o⟩ =>
      some ⟨.push .recall, c+1, k, na, nb, ne, np, g, (x,x)::a, b, f, e, v, l, r, q, o⟩
  | ⟨.push .load, c, 0, na+1, nb, ne, np, g, a, b, f, e, [], l, r, q, o⟩ =>
      some ⟨.pop .take, c, 0, na, nb, ne, np, g+1, a, b, f, e, [], l, r, q, o⟩
  | ⟨.push .take, c, 0, na, nb+1, ne, np, g, a, b, f, e, [], l, r, q, o⟩ =>
      some ⟨.form, c, 0, na, nb, ne, np, g+1, a, b, f, e, [], l, r, q, o⟩
  | ⟨.push .park, c, 0, na, nb, ne, np, g+1, a, b, f, e, [], l, r, q, o⟩ =>
      some ⟨.pop .take, c, 0, na, nb, ne, np+1, g, a, b, f, e, [], l, r, q, o⟩
  | ⟨.push .drop, c, 0, na, nb, ne, np, g+1, a, b, f, e, [], l, r, q, o⟩ =>
      some ⟨.pop .return, c, 0, na, nb, ne+1, np, g, a, b, f, e, [], l, r, q, o⟩
  | ⟨.push .return, c, 0, na, nb, ne, np+1, g, a, b, f, e, [], l, r, q, o⟩ =>
      some ⟨.pop .return, c, 0, na, nb+1, ne, np, g, a, b, f, e, [], l, r, q, o⟩
  | ⟨.push .recall, c, 0, na, nb, ne+1, np, g, a, b, f, e, [], l, r, q, o⟩ =>
      some ⟨.pop .recall, c, 0, na+1, nb, ne, np, g, a, b, f, e, [], l, r, q, o⟩
  | ⟨.form, c, k, na, nb, ne, np, g, a, b, f, e, v, (x,_)::l, (y,_)::r, q, o⟩ =>
      some ⟨.form, c, k, na, nb, ne, np, g, a, b, f, e, v, l, r, {q with query := (x,y)::q.query}, o⟩
  | ⟨.form, c, k, na, nb, ne, np, g, a, b, f, e, v, [], [], q, o⟩ =>
      some ⟨.ask, c, k, na, nb, ne, np, g, a, b, f, e, v, [], [], launch q, o⟩
  | ⟨.ask, c, k, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ =>
      match Probe.step q with
      | some t => some ⟨.ask, c, k, na, nb, ne, np, g, a, b, f, e, v, l, r, t, o⟩
      | none => if q.pc = .done then some ⟨.back, c, k, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ else none
  | ⟨.back, c, k, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ =>
      match q.query with
      | (x,y)::qs => some ⟨.back, c, k, na, nb, ne, np, g, a, b, f, e, v, (x,x)::l, (y,y)::r, {q with query := qs}, o⟩
      | [] => some ⟨.pop .park, c, k, na, nb, ne, np, g, a, b, f, e, v, l, r, q, q.seen::o⟩
  | _ => none

/-- Clock and count marks, two bits per tape symbol, the probe's own
cells, the answer bits and four mode bits. -/
def cells (s : State) :=
  s.clock + s.spent + s.left + s.right + s.held + s.parked + s.carry +
    2*(s.a.length + s.b.length + s.f.length + s.e.length + s.via.length + s.l.length + s.r.length) +
    Probe.cells s.probe + s.out.length + 4

/-- One cursor move: $p$ pops, the turn, $p$ pushes and the handover. -/
def move (p : Nat) := 2*p+2

/-- One pair: take the right name, ask, and park it. -/
def pair (m p : Nat) := 6*p + Probe.time m p + 7

/-- One row: load, the right dictionary, the exit, park, the return of
the right names and its exit. -/
def row (m p d' : Nat) := d'*(pair m p + move p) + 2*(move p) + 2

/-- One row per left name, then the recall of the left dictionary. -/
def time (d d' p m : Nat) := d*(row m p d' + move p) + 2

/-- The halt is the peak: the probe at rest, the clock, the name counts,
both dictionaries, four mode bits and one bit per ordered pair. -/
def space (m p d d' : Nat) := (m + 2*(m*p) + 5) + p + 2*(d*p) + 2*(d'*p) + d + d' + 4 + d*d'

def answer (es : List (Row p w)) (x y : BitVec p) : Bool := Build.graph names es x.toNat y.toNat

/-- Row-major answers: the left name advances slowest, the right name is
read top first, and the latest answer is on top. -/
def table (es : List (Row p w)) (xs ys : List (BitVec p)) : List Bool :=
  xs.flatMap fun x => ys.map fun y => answer es x y

/-- The probe is parked at the start. -/
def start (m : Nat) (xs ys : List (BitVec p)) (ts : Tape) : State :=
  ⟨.pop .load, p, 0, xs.length, ys.length, 0, 0, 0, Dict.file xs, Dict.file ys, [], [], [], [], [],
    ⟨.done, m, 0, [], [], ts, [], true, false⟩, []⟩

/-- Both dictionaries and the parked probe; the answers are reversed on top. -/
def finish (m : Nat) (xs ys : List (BitVec p)) (ts : Tape) (o : List Bool) : State :=
  ⟨.done, p, 0, xs.length, ys.length, 0, 0, 0, Dict.file xs, Dict.file ys, [], [], [], [], [],
    ⟨.done, m, 0, [], [], ts, [], true, false⟩, o⟩

theorem halt (m : Nat) (xs ys : List (BitVec p)) (ts : Tape) (o : List Bool) :
    step (finish m xs ys ts o) = none := rfl

theorem retime {n k : Nat} {s u : State} (h : Run step s n u) (e : n = k) : Run step s k u := e ▸ h

theorem Span.retime {K n k : Nat} {s u : State} (h : Span step cells K s n u) (e : n = k) :
    Span step cells K s k u := e ▸ h

theorem entry_copy (x : BitVec p) : Dict.entry x = (word x).map Dict.copy := rfl

theorem length_entry (x : BitVec p) : (word x).length = p := length_word x

theorem keep_copy (u : Word) : ((u.reverse.map Dict.copy).map keep).reverse = u.map Dict.copy := by
  rw [List.map_map, show keep ∘ Dict.copy = Dict.copy from rfl, List.map_reverse,
    List.reverse_reverse]

/-- The turned name, pushed again, is the entry again. -/
theorem turn (x : BitVec p) :
    (((word x).reverse.map Dict.copy).map keep).reverse = Dict.entry x := by
  rw [keep_copy, entry_copy]

theorem file_cons (x : BitVec p) (ds : List (BitVec p)) :
    Dict.file (x :: ds) = Dict.entry x ++ Dict.file ds := List.flatMap_cons

theorem file_append (xs zs : List (BitVec p)) :
    Dict.file (xs ++ zs) = Dict.file xs ++ Dict.file zs := List.flatMap_append

theorem add_succ_comm (n m : Nat) : n + (m + 1) = n + 1 + m := by omega

theorem start_cells (m : Nat) (xs ys : List (BitVec p)) (ts : Tape) (hts : ts.length = m*p) :
    cells (start m xs ys ts) + xs.length*ys.length = space m p xs.length ys.length := by
  simp only [cells, start, Probe.cells, List.length_nil, Dict.length_file, space, hts]
  omega

variable {K : Nat}
/-! ### Pops -/
/-- Pop one doubled word from the left dictionary onto the turn stack,
parking one mark per symbol. -/
private theorem popLoadAux (u : Word) (tail b f e l r : Tape) (na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat} : ∀ (v : Tape) (k : Nat),
    cells ⟨.pop .load, u.length, k, na+1, nb, ne, np, g, u.map Dict.copy ++ tail, b, f, e, v, l, r, q, o⟩ ≤ K →
    Span step cells K ⟨.pop .load, u.length, k, na+1, nb, ne, np, g, u.map Dict.copy ++ tail, b, f, e, v, l, r, q, o⟩
      (u.length+1)
      ⟨.push .load, 0, k+u.length, na+1, nb, ne, np, g, tail, b, f, e, u.reverse.map Dict.copy ++ v, l, r, q, o⟩ := by
  induction u with
  | nil =>
    intro v k le
    have e1 : step ⟨.pop .load, 0, k, na+1, nb, ne, np, g, ([] : Word).map Dict.copy ++ tail, b, f, e, v, l, r, q, o⟩ =
        some ⟨.push .load, 0, k+0, na+1, nb, ne, np, g, tail, b, f, e, ([] : Word).reverse.map Dict.copy ++ v, l, r, q, o⟩ := rfl
    have c0 : cells ⟨.push .load, 0, k+0, na+1, nb, ne, np, g, tail, b, f, e, ([] : Word).reverse.map Dict.copy ++ v, l, r, q, o⟩ ≤ K := by
      have := le
      simp only [cells, List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] at this ⊢
      omega
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    exact Span.retime (.next le e1 (.stop c0)) (by omega)
  | cons x u ih =>
    intro v k le
    have via : ((x :: u).reverse.map Dict.copy ++ v : Tape) = u.reverse.map Dict.copy ++ (x,x) :: v := by
      simp [List.reverse_cons, List.map_append, Dict.copy]
    rw [via, List.length_cons]
    have arith : k + (u.length + 1) = (k+1) + u.length := by omega
    rw [arith]
    refine .next le rfl (ih ((x,x) :: v) (k+1) ?_)
    have := le
    simp only [cells, List.length_cons, List.length_map, List.length_append] at this ⊢
    omega

/-- Pop one doubled word. -/
private theorem popLoad (u : Word) (tail v b f e l r : Tape) (k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.pop .load, u.length, k, na+1, nb, ne, np, g, u.map Dict.copy ++ tail, b, f, e, v, l, r, q, o⟩ ≤ K) :
    Span step cells K ⟨.pop .load, u.length, k, na+1, nb, ne, np, g, u.map Dict.copy ++ tail, b, f, e, v, l, r, q, o⟩
      (u.length+1)
      ⟨.push .load, 0, k+u.length, na+1, nb, ne, np, g, tail, b, f, e, u.reverse.map Dict.copy ++ v, l, r, q, o⟩ :=
  popLoadAux u tail b f e l r na nb ne np g q o v k le

/-- Pop one doubled word from the right dictionary. -/
private theorem popTakeAux (u : Word) (tail a f e l r : Tape) (na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat} : ∀ (v : Tape) (k : Nat),
    cells ⟨.pop .take, u.length, k, na, nb+1, ne, np, g, a, u.map Dict.copy ++ tail, f, e, v, l, r, q, o⟩ ≤ K →
    Span step cells K ⟨.pop .take, u.length, k, na, nb+1, ne, np, g, a, u.map Dict.copy ++ tail, f, e, v, l, r, q, o⟩
      (u.length+1)
      ⟨.push .take, 0, k+u.length, na, nb+1, ne, np, g, a, tail, f, e, u.reverse.map Dict.copy ++ v, l, r, q, o⟩ := by
  induction u with
  | nil =>
    intro v k le
    have e1 : step ⟨.pop .take, 0, k, na, nb+1, ne, np, g, a, ([] : Word).map Dict.copy ++ tail, f, e, v, l, r, q, o⟩ =
        some ⟨.push .take, 0, k+0, na, nb+1, ne, np, g, a, tail, f, e, ([] : Word).reverse.map Dict.copy ++ v, l, r, q, o⟩ := rfl
    have c0 : cells ⟨.push .take, 0, k+0, na, nb+1, ne, np, g, a, tail, f, e, ([] : Word).reverse.map Dict.copy ++ v, l, r, q, o⟩ ≤ K := by
      have := le
      simp only [cells, List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] at this ⊢
      omega
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    exact Span.retime (.next le e1 (.stop c0)) (by omega)
  | cons x u ih =>
    intro v k le
    have via : ((x :: u).reverse.map Dict.copy ++ v : Tape) = u.reverse.map Dict.copy ++ (x,x) :: v := by
      simp [List.reverse_cons, List.map_append, Dict.copy]
    rw [via, List.length_cons]
    have arith : k + (u.length + 1) = (k+1) + u.length := by omega
    rw [arith]
    refine .next le rfl (ih ((x,x) :: v) (k+1) ?_)
    have := le
    simp only [cells, List.length_cons, List.length_map, List.length_append] at this ⊢
    omega

/-- Pop one doubled word. -/
private theorem popTake (u : Word) (tail v a f e l r : Tape) (k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.pop .take, u.length, k, na, nb+1, ne, np, g, a, u.map Dict.copy ++ tail, f, e, v, l, r, q, o⟩ ≤ K) :
    Span step cells K ⟨.pop .take, u.length, k, na, nb+1, ne, np, g, a, u.map Dict.copy ++ tail, f, e, v, l, r, q, o⟩
      (u.length+1)
      ⟨.push .take, 0, k+u.length, na, nb+1, ne, np, g, a, tail, f, e, u.reverse.map Dict.copy ++ v, l, r, q, o⟩ :=
  popTakeAux u tail a f e l r na nb ne np g q o v k le

/-- Pop the right register onto the turn stack. -/
private theorem popParkAux (u : Word) (a b f e l : Tape) (na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat} : ∀ (v : Tape) (k : Nat),
    cells ⟨.pop .park, u.length, k, na, nb, ne, np, g+1, a, b, f, e, v, l, u.map Dict.copy, q, o⟩ ≤ K →
    Span step cells K ⟨.pop .park, u.length, k, na, nb, ne, np, g+1, a, b, f, e, v, l, u.map Dict.copy, q, o⟩
      (u.length+1)
      ⟨.push .park, 0, k+u.length, na, nb, ne, np, g+1, a, b, f, e, u.reverse.map Dict.copy ++ v, l, [], q, o⟩ := by
  induction u with
  | nil =>
    intro v k le
    have e1 : step ⟨.pop .park, 0, k, na, nb, ne, np, g+1, a, b, f, e, v, l, ([] : Word).map Dict.copy, q, o⟩ =
        some ⟨.push .park, 0, k+0, na, nb, ne, np, g+1, a, b, f, e, ([] : Word).reverse.map Dict.copy ++ v, l, [], q, o⟩ := rfl
    have c0 : cells ⟨.push .park, 0, k+0, na, nb, ne, np, g+1, a, b, f, e, ([] : Word).reverse.map Dict.copy ++ v, l, [], q, o⟩ ≤ K := by
      have := le
      simp only [cells, List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] at this ⊢
      omega
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    exact Span.retime (.next le e1 (.stop c0)) (by omega)
  | cons x u ih =>
    intro v k le
    have via : ((x :: u).reverse.map Dict.copy ++ v : Tape) = u.reverse.map Dict.copy ++ (x,x) :: v := by
      simp [List.reverse_cons, List.map_append, Dict.copy]
    rw [via, List.length_cons]
    have arith : k + (u.length + 1) = (k+1) + u.length := by omega
    rw [arith]
    refine .next le rfl (ih ((x,x) :: v) (k+1) ?_)
    have := le
    simp only [cells, List.length_cons, List.length_map] at this ⊢
    omega

/-- Pop one doubled word. -/
private theorem popPark (u : Word) (v a b f e l : Tape) (k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.pop .park, u.length, k, na, nb, ne, np, g+1, a, b, f, e, v, l, u.map Dict.copy, q, o⟩ ≤ K) :
    Span step cells K ⟨.pop .park, u.length, k, na, nb, ne, np, g+1, a, b, f, e, v, l, u.map Dict.copy, q, o⟩
      (u.length+1)
      ⟨.push .park, 0, k+u.length, na, nb, ne, np, g+1, a, b, f, e, u.reverse.map Dict.copy ++ v, l, [], q, o⟩ :=
  popParkAux u a b f e l na nb ne np g q o v k le

/-- Pop the left register onto the turn stack. -/
private theorem popDropAux (u : Word) (a b f e r : Tape) (na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat} : ∀ (v : Tape) (k : Nat),
    cells ⟨.pop .drop, u.length, k, na, nb, ne, np, g+1, a, b, f, e, v, u.map Dict.copy, r, q, o⟩ ≤ K →
    Span step cells K ⟨.pop .drop, u.length, k, na, nb, ne, np, g+1, a, b, f, e, v, u.map Dict.copy, r, q, o⟩
      (u.length+1)
      ⟨.push .drop, 0, k+u.length, na, nb, ne, np, g+1, a, b, f, e, u.reverse.map Dict.copy ++ v, [], r, q, o⟩ := by
  induction u with
  | nil =>
    intro v k le
    have e1 : step ⟨.pop .drop, 0, k, na, nb, ne, np, g+1, a, b, f, e, v, ([] : Word).map Dict.copy, r, q, o⟩ =
        some ⟨.push .drop, 0, k+0, na, nb, ne, np, g+1, a, b, f, e, ([] : Word).reverse.map Dict.copy ++ v, [], r, q, o⟩ := rfl
    have c0 : cells ⟨.push .drop, 0, k+0, na, nb, ne, np, g+1, a, b, f, e, ([] : Word).reverse.map Dict.copy ++ v, [], r, q, o⟩ ≤ K := by
      have := le
      simp only [cells, List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] at this ⊢
      omega
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    exact Span.retime (.next le e1 (.stop c0)) (by omega)
  | cons x u ih =>
    intro v k le
    have via : ((x :: u).reverse.map Dict.copy ++ v : Tape) = u.reverse.map Dict.copy ++ (x,x) :: v := by
      simp [List.reverse_cons, List.map_append, Dict.copy]
    rw [via, List.length_cons]
    have arith : k + (u.length + 1) = (k+1) + u.length := by omega
    rw [arith]
    refine .next le rfl (ih ((x,x) :: v) (k+1) ?_)
    have := le
    simp only [cells, List.length_cons, List.length_map] at this ⊢
    omega

/-- Pop one doubled word. -/
private theorem popDrop (u : Word) (v a b f e r : Tape) (k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.pop .drop, u.length, k, na, nb, ne, np, g+1, a, b, f, e, v, u.map Dict.copy, r, q, o⟩ ≤ K) :
    Span step cells K ⟨.pop .drop, u.length, k, na, nb, ne, np, g+1, a, b, f, e, v, u.map Dict.copy, r, q, o⟩
      (u.length+1)
      ⟨.push .drop, 0, k+u.length, na, nb, ne, np, g+1, a, b, f, e, u.reverse.map Dict.copy ++ v, [], r, q, o⟩ :=
  popDropAux u a b f e r na nb ne np g q o v k le

/-- Pop one doubled word from the parked right names. -/
private theorem popReturnAux (u : Word) (tail a b e l r : Tape) (na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat} : ∀ (v : Tape) (k : Nat),
    cells ⟨.pop .return, u.length, k, na, nb, ne, np+1, g, a, b, u.map Dict.copy ++ tail, e, v, l, r, q, o⟩ ≤ K →
    Span step cells K ⟨.pop .return, u.length, k, na, nb, ne, np+1, g, a, b, u.map Dict.copy ++ tail, e, v, l, r, q, o⟩
      (u.length+1)
      ⟨.push .return, 0, k+u.length, na, nb, ne, np+1, g, a, b, tail, e, u.reverse.map Dict.copy ++ v, l, r, q, o⟩ := by
  induction u with
  | nil =>
    intro v k le
    have e1 : step ⟨.pop .return, 0, k, na, nb, ne, np+1, g, a, b, ([] : Word).map Dict.copy ++ tail, e, v, l, r, q, o⟩ =
        some ⟨.push .return, 0, k+0, na, nb, ne, np+1, g, a, b, tail, e, ([] : Word).reverse.map Dict.copy ++ v, l, r, q, o⟩ := rfl
    have c0 : cells ⟨.push .return, 0, k+0, na, nb, ne, np+1, g, a, b, tail, e, ([] : Word).reverse.map Dict.copy ++ v, l, r, q, o⟩ ≤ K := by
      have := le
      simp only [cells, List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] at this ⊢
      omega
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    exact Span.retime (.next le e1 (.stop c0)) (by omega)
  | cons x u ih =>
    intro v k le
    have via : ((x :: u).reverse.map Dict.copy ++ v : Tape) = u.reverse.map Dict.copy ++ (x,x) :: v := by
      simp [List.reverse_cons, List.map_append, Dict.copy]
    rw [via, List.length_cons]
    have arith : k + (u.length + 1) = (k+1) + u.length := by omega
    rw [arith]
    refine .next le rfl (ih ((x,x) :: v) (k+1) ?_)
    have := le
    simp only [cells, List.length_cons, List.length_map, List.length_append] at this ⊢
    omega

/-- Pop one doubled word. -/
private theorem popReturn (u : Word) (tail v a b e l r : Tape) (k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.pop .return, u.length, k, na, nb, ne, np+1, g, a, b, u.map Dict.copy ++ tail, e, v, l, r, q, o⟩ ≤ K) :
    Span step cells K ⟨.pop .return, u.length, k, na, nb, ne, np+1, g, a, b, u.map Dict.copy ++ tail, e, v, l, r, q, o⟩
      (u.length+1)
      ⟨.push .return, 0, k+u.length, na, nb, ne, np+1, g, a, b, tail, e, u.reverse.map Dict.copy ++ v, l, r, q, o⟩ :=
  popReturnAux u tail a b e l r na nb ne np g q o v k le

/-- Pop one doubled word from the exhausted left tape. -/
private theorem popRecallAux (u : Word) (tail a b f l r : Tape) (na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat} : ∀ (v : Tape) (k : Nat),
    cells ⟨.pop .recall, u.length, k, na, nb, ne+1, np, g, a, b, f, u.map Dict.copy ++ tail, v, l, r, q, o⟩ ≤ K →
    Span step cells K ⟨.pop .recall, u.length, k, na, nb, ne+1, np, g, a, b, f, u.map Dict.copy ++ tail, v, l, r, q, o⟩
      (u.length+1)
      ⟨.push .recall, 0, k+u.length, na, nb, ne+1, np, g, a, b, f, tail, u.reverse.map Dict.copy ++ v, l, r, q, o⟩ := by
  induction u with
  | nil =>
    intro v k le
    have e1 : step ⟨.pop .recall, 0, k, na, nb, ne+1, np, g, a, b, f, ([] : Word).map Dict.copy ++ tail, v, l, r, q, o⟩ =
        some ⟨.push .recall, 0, k+0, na, nb, ne+1, np, g, a, b, f, tail, ([] : Word).reverse.map Dict.copy ++ v, l, r, q, o⟩ := rfl
    have c0 : cells ⟨.push .recall, 0, k+0, na, nb, ne+1, np, g, a, b, f, tail, ([] : Word).reverse.map Dict.copy ++ v, l, r, q, o⟩ ≤ K := by
      have := le
      simp only [cells, List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] at this ⊢
      omega
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    exact Span.retime (.next le e1 (.stop c0)) (by omega)
  | cons x u ih =>
    intro v k le
    have via : ((x :: u).reverse.map Dict.copy ++ v : Tape) = u.reverse.map Dict.copy ++ (x,x) :: v := by
      simp [List.reverse_cons, List.map_append, Dict.copy]
    rw [via, List.length_cons]
    have arith : k + (u.length + 1) = (k+1) + u.length := by omega
    rw [arith]
    refine .next le rfl (ih ((x,x) :: v) (k+1) ?_)
    have := le
    simp only [cells, List.length_cons, List.length_map, List.length_append] at this ⊢
    omega

/-- Pop one doubled word. -/
private theorem popRecall (u : Word) (tail v a b f l r : Tape) (k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.pop .recall, u.length, k, na, nb, ne+1, np, g, a, b, f, u.map Dict.copy ++ tail, v, l, r, q, o⟩ ≤ K) :
    Span step cells K ⟨.pop .recall, u.length, k, na, nb, ne+1, np, g, a, b, f, u.map Dict.copy ++ tail, v, l, r, q, o⟩
      (u.length+1)
      ⟨.push .recall, 0, k+u.length, na, nb, ne+1, np, g, a, b, f, tail, u.reverse.map Dict.copy ++ v, l, r, q, o⟩ :=
  popRecallAux u tail a b f l r na nb ne np g q o v k le

/-! ### Pushes -/
/-- Push the whole turn stack onto the left register, returning one mark per symbol. -/
private theorem pushLoadAux (v : Tape) (a b f e r : Tape) (k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat} : ∀ (d : Tape) (c : Nat),
    cells ⟨.push .load, c, k+v.length, na, nb, ne, np, g, a, b, f, e, v, d, r, q, o⟩ ≤ K →
    Span step cells K ⟨.push .load, c, k+v.length, na, nb, ne, np, g, a, b, f, e, v, d, r, q, o⟩ (v.length)
      ⟨.push .load, c+v.length, k, na, nb, ne, np, g, a, b, f, e, [], (v.map keep).reverse ++ d, r, q, o⟩ := by
  induction v with
  | nil =>
    intro d c le
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero]
    exact .stop le
  | cons x v ih =>
    intro d c le
    obtain ⟨u,w⟩ := x
    have e1 : step ⟨.push .load, c, k+((u,w) :: v).length, na, nb, ne, np, g, a, b, f, e, (u,w) :: v, d, r, q, o⟩ =
        some ⟨.push .load, c+1, k+v.length, na, nb, ne, np, g, a, b, f, e, v, (u,u) :: d, r, q, o⟩ := rfl
    have end_eq : ((v.map keep).reverse ++ keep (u,w) :: d : Tape) = (((u,w) :: v).map keep).reverse ++ d := by
      simp [List.map_cons, keep]
    have clock : c + ((u,w) :: v).length = (c+1) + v.length := by simp only [List.length_cons]; omega
    rw [← end_eq, clock, List.length_cons]
    refine .next le e1 (ih ((keep (u,w)) :: d) (c+1) ?_)
    have := le
    simp only [cells, List.length_cons] at this ⊢
    omega

/-- Push the whole turn stack. -/
private theorem pushLoad (v : Tape) (a b f e l r : Tape) (c k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.push .load, c, k+v.length, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ ≤ K) :
    Span step cells K ⟨.push .load, c, k+v.length, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ (v.length)
      ⟨.push .load, c+v.length, k, na, nb, ne, np, g, a, b, f, e, [], (v.map keep).reverse ++ l, r, q, o⟩ :=
  pushLoadAux v a b f e r k na nb ne np g q o l c le

/-- Push the whole turn stack onto the right register. -/
private theorem pushTakeAux (v : Tape) (a b f e l : Tape) (k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat} : ∀ (d : Tape) (c : Nat),
    cells ⟨.push .take, c, k+v.length, na, nb, ne, np, g, a, b, f, e, v, l, d, q, o⟩ ≤ K →
    Span step cells K ⟨.push .take, c, k+v.length, na, nb, ne, np, g, a, b, f, e, v, l, d, q, o⟩ (v.length)
      ⟨.push .take, c+v.length, k, na, nb, ne, np, g, a, b, f, e, [], l, (v.map keep).reverse ++ d, q, o⟩ := by
  induction v with
  | nil =>
    intro d c le
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero]
    exact .stop le
  | cons x v ih =>
    intro d c le
    obtain ⟨u,w⟩ := x
    have e1 : step ⟨.push .take, c, k+((u,w) :: v).length, na, nb, ne, np, g, a, b, f, e, (u,w) :: v, l, d, q, o⟩ =
        some ⟨.push .take, c+1, k+v.length, na, nb, ne, np, g, a, b, f, e, v, l, (u,u) :: d, q, o⟩ := rfl
    have end_eq : ((v.map keep).reverse ++ keep (u,w) :: d : Tape) = (((u,w) :: v).map keep).reverse ++ d := by
      simp [List.map_cons, keep]
    have clock : c + ((u,w) :: v).length = (c+1) + v.length := by simp only [List.length_cons]; omega
    rw [← end_eq, clock, List.length_cons]
    refine .next le e1 (ih ((keep (u,w)) :: d) (c+1) ?_)
    have := le
    simp only [cells, List.length_cons] at this ⊢
    omega

/-- Push the whole turn stack. -/
private theorem pushTake (v : Tape) (a b f e l r : Tape) (c k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.push .take, c, k+v.length, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ ≤ K) :
    Span step cells K ⟨.push .take, c, k+v.length, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ (v.length)
      ⟨.push .take, c+v.length, k, na, nb, ne, np, g, a, b, f, e, [], l, (v.map keep).reverse ++ r, q, o⟩ :=
  pushTakeAux v a b f e l k na nb ne np g q o r c le

/-- Push the whole turn stack onto the parked right names. -/
private theorem pushParkAux (v : Tape) (a b e l r : Tape) (k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat} : ∀ (d : Tape) (c : Nat),
    cells ⟨.push .park, c, k+v.length, na, nb, ne, np, g, a, b, d, e, v, l, r, q, o⟩ ≤ K →
    Span step cells K ⟨.push .park, c, k+v.length, na, nb, ne, np, g, a, b, d, e, v, l, r, q, o⟩ (v.length)
      ⟨.push .park, c+v.length, k, na, nb, ne, np, g, a, b, (v.map keep).reverse ++ d, e, [], l, r, q, o⟩ := by
  induction v with
  | nil =>
    intro d c le
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero]
    exact .stop le
  | cons x v ih =>
    intro d c le
    obtain ⟨u,w⟩ := x
    have e1 : step ⟨.push .park, c, k+((u,w) :: v).length, na, nb, ne, np, g, a, b, d, e, (u,w) :: v, l, r, q, o⟩ =
        some ⟨.push .park, c+1, k+v.length, na, nb, ne, np, g, a, b, (u,u) :: d, e, v, l, r, q, o⟩ := rfl
    have end_eq : ((v.map keep).reverse ++ keep (u,w) :: d : Tape) = (((u,w) :: v).map keep).reverse ++ d := by
      simp [List.map_cons, keep]
    have clock : c + ((u,w) :: v).length = (c+1) + v.length := by simp only [List.length_cons]; omega
    rw [← end_eq, clock, List.length_cons]
    refine .next le e1 (ih ((keep (u,w)) :: d) (c+1) ?_)
    have := le
    simp only [cells, List.length_cons] at this ⊢
    omega

/-- Push the whole turn stack. -/
private theorem pushPark (v : Tape) (a b f e l r : Tape) (c k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.push .park, c, k+v.length, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ ≤ K) :
    Span step cells K ⟨.push .park, c, k+v.length, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ (v.length)
      ⟨.push .park, c+v.length, k, na, nb, ne, np, g, a, b, (v.map keep).reverse ++ f, e, [], l, r, q, o⟩ :=
  pushParkAux v a b e l r k na nb ne np g q o f c le

/-- Push the whole turn stack onto the exhausted left tape. -/
private theorem pushDropAux (v : Tape) (a b f l r : Tape) (k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat} : ∀ (d : Tape) (c : Nat),
    cells ⟨.push .drop, c, k+v.length, na, nb, ne, np, g, a, b, f, d, v, l, r, q, o⟩ ≤ K →
    Span step cells K ⟨.push .drop, c, k+v.length, na, nb, ne, np, g, a, b, f, d, v, l, r, q, o⟩ (v.length)
      ⟨.push .drop, c+v.length, k, na, nb, ne, np, g, a, b, f, (v.map keep).reverse ++ d, [], l, r, q, o⟩ := by
  induction v with
  | nil =>
    intro d c le
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero]
    exact .stop le
  | cons x v ih =>
    intro d c le
    obtain ⟨u,w⟩ := x
    have e1 : step ⟨.push .drop, c, k+((u,w) :: v).length, na, nb, ne, np, g, a, b, f, d, (u,w) :: v, l, r, q, o⟩ =
        some ⟨.push .drop, c+1, k+v.length, na, nb, ne, np, g, a, b, f, (u,u) :: d, v, l, r, q, o⟩ := rfl
    have end_eq : ((v.map keep).reverse ++ keep (u,w) :: d : Tape) = (((u,w) :: v).map keep).reverse ++ d := by
      simp [List.map_cons, keep]
    have clock : c + ((u,w) :: v).length = (c+1) + v.length := by simp only [List.length_cons]; omega
    rw [← end_eq, clock, List.length_cons]
    refine .next le e1 (ih ((keep (u,w)) :: d) (c+1) ?_)
    have := le
    simp only [cells, List.length_cons] at this ⊢
    omega

/-- Push the whole turn stack. -/
private theorem pushDrop (v : Tape) (a b f e l r : Tape) (c k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.push .drop, c, k+v.length, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ ≤ K) :
    Span step cells K ⟨.push .drop, c, k+v.length, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ (v.length)
      ⟨.push .drop, c+v.length, k, na, nb, ne, np, g, a, b, f, (v.map keep).reverse ++ e, [], l, r, q, o⟩ :=
  pushDropAux v a b f l r k na nb ne np g q o e c le

/-- Push the whole turn stack onto the right dictionary. -/
private theorem pushReturnAux (v : Tape) (a f e l r : Tape) (k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat} : ∀ (d : Tape) (c : Nat),
    cells ⟨.push .return, c, k+v.length, na, nb, ne, np, g, a, d, f, e, v, l, r, q, o⟩ ≤ K →
    Span step cells K ⟨.push .return, c, k+v.length, na, nb, ne, np, g, a, d, f, e, v, l, r, q, o⟩ (v.length)
      ⟨.push .return, c+v.length, k, na, nb, ne, np, g, a, (v.map keep).reverse ++ d, f, e, [], l, r, q, o⟩ := by
  induction v with
  | nil =>
    intro d c le
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero]
    exact .stop le
  | cons x v ih =>
    intro d c le
    obtain ⟨u,w⟩ := x
    have e1 : step ⟨.push .return, c, k+((u,w) :: v).length, na, nb, ne, np, g, a, d, f, e, (u,w) :: v, l, r, q, o⟩ =
        some ⟨.push .return, c+1, k+v.length, na, nb, ne, np, g, a, (u,u) :: d, f, e, v, l, r, q, o⟩ := rfl
    have end_eq : ((v.map keep).reverse ++ keep (u,w) :: d : Tape) = (((u,w) :: v).map keep).reverse ++ d := by
      simp [List.map_cons, keep]
    have clock : c + ((u,w) :: v).length = (c+1) + v.length := by simp only [List.length_cons]; omega
    rw [← end_eq, clock, List.length_cons]
    refine .next le e1 (ih ((keep (u,w)) :: d) (c+1) ?_)
    have := le
    simp only [cells, List.length_cons] at this ⊢
    omega

/-- Push the whole turn stack. -/
private theorem pushReturn (v : Tape) (a b f e l r : Tape) (c k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.push .return, c, k+v.length, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ ≤ K) :
    Span step cells K ⟨.push .return, c, k+v.length, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ (v.length)
      ⟨.push .return, c+v.length, k, na, nb, ne, np, g, a, (v.map keep).reverse ++ b, f, e, [], l, r, q, o⟩ :=
  pushReturnAux v a f e l r k na nb ne np g q o b c le

/-- Push the whole turn stack onto the left dictionary. -/
private theorem pushRecallAux (v : Tape) (b f e l r : Tape) (k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat} : ∀ (d : Tape) (c : Nat),
    cells ⟨.push .recall, c, k+v.length, na, nb, ne, np, g, d, b, f, e, v, l, r, q, o⟩ ≤ K →
    Span step cells K ⟨.push .recall, c, k+v.length, na, nb, ne, np, g, d, b, f, e, v, l, r, q, o⟩ (v.length)
      ⟨.push .recall, c+v.length, k, na, nb, ne, np, g, (v.map keep).reverse ++ d, b, f, e, [], l, r, q, o⟩ := by
  induction v with
  | nil =>
    intro d c le
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero]
    exact .stop le
  | cons x v ih =>
    intro d c le
    obtain ⟨u,w⟩ := x
    have e1 : step ⟨.push .recall, c, k+((u,w) :: v).length, na, nb, ne, np, g, d, b, f, e, (u,w) :: v, l, r, q, o⟩ =
        some ⟨.push .recall, c+1, k+v.length, na, nb, ne, np, g, (u,u) :: d, b, f, e, v, l, r, q, o⟩ := rfl
    have end_eq : ((v.map keep).reverse ++ keep (u,w) :: d : Tape) = (((u,w) :: v).map keep).reverse ++ d := by
      simp [List.map_cons, keep]
    have clock : c + ((u,w) :: v).length = (c+1) + v.length := by simp only [List.length_cons]; omega
    rw [← end_eq, clock, List.length_cons]
    refine .next le e1 (ih ((keep (u,w)) :: d) (c+1) ?_)
    have := le
    simp only [cells, List.length_cons] at this ⊢
    omega

/-- Push the whole turn stack. -/
private theorem pushRecall (v : Tape) (a b f e l r : Tape) (c k na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.push .recall, c, k+v.length, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ ≤ K) :
    Span step cells K ⟨.push .recall, c, k+v.length, na, nb, ne, np, g, a, b, f, e, v, l, r, q, o⟩ (v.length)
      ⟨.push .recall, c+v.length, k, na, nb, ne, np, g, (v.map keep).reverse ++ a, b, f, e, [], l, r, q, o⟩ :=
  pushRecallAux v b f e l r k na nb ne np g q o a c le

/-! ### Moves -/
/-- Load the top left name into the left register. Its count mark is
carried by the register and the first right name is due. -/
private theorem loadSpan (x : BitVec p) (a b f e r : Tape) (na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.pop .load, p, 0, na+1, nb, ne, np, g, Dict.entry x ++ a, b, f, e, [], [], r, q, o⟩ ≤ K) :
    Span step cells K ⟨.pop .load, p, 0, na+1, nb, ne, np, g, Dict.entry x ++ a, b, f, e, [], [], r, q, o⟩ (move p)
      ⟨.pop .take, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], Dict.entry x, r, q, o⟩ := by
  have h1 : Span step cells K ⟨.pop .load, p, 0, na+1, nb, ne, np, g, Dict.entry x ++ a, b, f, e, [], [], r, q, o⟩
      (p+1) ⟨.push .load, 0, p, na+1, nb, ne, np, g, a, b, f, e, ((word x).reverse.map Dict.copy), [], r, q, o⟩ := by
    have h := popLoad (word x) a [] b f e [] r 0 (na) (nb) (ne) (np) (g) q o (K := K)
      (by simpa only [entry_copy, ← length_entry x] using le)
    simpa only [entry_copy, length_entry x, Nat.zero_add, List.append_nil] using h
  have h2 : Span step cells K ⟨.push .load, 0, p, na+1, nb, ne, np, g, a, b, f, e, ((word x).reverse.map Dict.copy), [], r, q, o⟩
      p ⟨.push .load, p, 0, na+1, nb, ne, np, g, a, b, f, e, [], Dict.entry x, r, q, o⟩ := by
    have h := pushLoad ((word x).reverse.map Dict.copy) a b f e [] r 0 0 (na+1) (nb) (ne) (np) (g) q o (K := K)
      (by simpa only [List.length_map, List.length_reverse, length_entry x, Nat.zero_add] using
        h1.bound h1.run (Nat.le_refl _))
    rw [turn] at h
    simpa only [List.length_map, List.length_reverse, length_entry x, Nat.zero_add, List.append_nil, file_cons] using h
  have c2 := h2.bound h2.run (Nat.le_refl _)
  have e2 : step ⟨.push .load, p, 0, na+1, nb, ne, np, g, a, b, f, e, [], Dict.entry x, r, q, o⟩ =
      some ⟨.pop .take, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], Dict.entry x, r, q, o⟩ := rfl
  have c3 : cells ⟨.pop .take, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], Dict.entry x, r, q, o⟩ ≤ K := by
    have := c2
    simp only [cells] at this ⊢
    omega
  exact Span.retime (h1.append (h2.append (.next c2 e2 (.stop c3)))) (by unfold move; omega)

/-- Take the top right name into the right register. Its count mark is
carried and the query formation starts. -/
private theorem takeSpan (x : BitVec p) (a b f e l : Tape) (na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.pop .take, p, 0, na, nb+1, ne, np, g, a, Dict.entry x ++ b, f, e, [], l, [], q, o⟩ ≤ K) :
    Span step cells K ⟨.pop .take, p, 0, na, nb+1, ne, np, g, a, Dict.entry x ++ b, f, e, [], l, [], q, o⟩ (move p)
      ⟨.form, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], l, Dict.entry x, q, o⟩ := by
  have h1 : Span step cells K ⟨.pop .take, p, 0, na, nb+1, ne, np, g, a, Dict.entry x ++ b, f, e, [], l, [], q, o⟩
      (p+1) ⟨.push .take, 0, p, na, nb+1, ne, np, g, a, b, f, e, ((word x).reverse.map Dict.copy), l, [], q, o⟩ := by
    have h := popTake (word x) b [] a f e l [] 0 (na) (nb) (ne) (np) (g) q o (K := K)
      (by simpa only [entry_copy, ← length_entry x] using le)
    simpa only [entry_copy, length_entry x, Nat.zero_add, List.append_nil] using h
  have h2 : Span step cells K ⟨.push .take, 0, p, na, nb+1, ne, np, g, a, b, f, e, ((word x).reverse.map Dict.copy), l, [], q, o⟩
      p ⟨.push .take, p, 0, na, nb+1, ne, np, g, a, b, f, e, [], l, Dict.entry x, q, o⟩ := by
    have h := pushTake ((word x).reverse.map Dict.copy) a b f e l [] 0 0 (na) (nb+1) (ne) (np) (g) q o (K := K)
      (by simpa only [List.length_map, List.length_reverse, length_entry x, Nat.zero_add] using
        h1.bound h1.run (Nat.le_refl _))
    rw [turn] at h
    simpa only [List.length_map, List.length_reverse, length_entry x, Nat.zero_add, List.append_nil, file_cons] using h
  have c2 := h2.bound h2.run (Nat.le_refl _)
  have e2 : step ⟨.push .take, p, 0, na, nb+1, ne, np, g, a, b, f, e, [], l, Dict.entry x, q, o⟩ =
      some ⟨.form, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], l, Dict.entry x, q, o⟩ := rfl
  have c3 : cells ⟨.form, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], l, Dict.entry x, q, o⟩ ≤ K := by
    have := c2
    simp only [cells] at this ⊢
    omega
  exact Span.retime (h1.append (h2.append (.next c2 e2 (.stop c3)))) (by unfold move; omega)

/-- Park the right register on top of the parked right names. Its mark
moves from the carry to the parked count and the next right name is due. -/
private theorem parkSpan (x : BitVec p) (a b f e l : Tape) (na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.pop .park, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], l, Dict.entry x, q, o⟩ ≤ K) :
    Span step cells K ⟨.pop .park, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], l, Dict.entry x, q, o⟩ (move p)
      ⟨.pop .take, p, 0, na, nb, ne, np+1, g, a, b, Dict.entry x ++ f, e, [], l, [], q, o⟩ := by
  have h1 : Span step cells K ⟨.pop .park, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], l, Dict.entry x, q, o⟩
      (p+1) ⟨.push .park, 0, p, na, nb, ne, np, g+1, a, b, f, e, ((word x).reverse.map Dict.copy), l, [], q, o⟩ := by
    have h := popPark (word x) [] a b f e l 0 (na) (nb) (ne) (np) (g) q o (K := K)
      (by simpa only [entry_copy, ← length_entry x] using le)
    simpa only [entry_copy, length_entry x, Nat.zero_add, List.append_nil] using h
  have h2 : Span step cells K ⟨.push .park, 0, p, na, nb, ne, np, g+1, a, b, f, e, ((word x).reverse.map Dict.copy), l, [], q, o⟩
      p ⟨.push .park, p, 0, na, nb, ne, np, g+1, a, b, Dict.entry x ++ f, e, [], l, [], q, o⟩ := by
    have h := pushPark ((word x).reverse.map Dict.copy) a b f e l [] 0 0 (na) (nb) (ne) (np) (g+1) q o (K := K)
      (by simpa only [List.length_map, List.length_reverse, length_entry x, Nat.zero_add] using
        h1.bound h1.run (Nat.le_refl _))
    rw [turn] at h
    simpa only [List.length_map, List.length_reverse, length_entry x, Nat.zero_add, List.append_nil, file_cons] using h
  have c2 := h2.bound h2.run (Nat.le_refl _)
  have e2 : step ⟨.push .park, p, 0, na, nb, ne, np, g+1, a, b, Dict.entry x ++ f, e, [], l, [], q, o⟩ =
      some ⟨.pop .take, p, 0, na, nb, ne, np+1, g, a, b, Dict.entry x ++ f, e, [], l, [], q, o⟩ := rfl
  have c3 : cells ⟨.pop .take, p, 0, na, nb, ne, np+1, g, a, b, Dict.entry x ++ f, e, [], l, [], q, o⟩ ≤ K := by
    have := c2
    simp only [cells] at this ⊢
    omega
  exact Span.retime (h1.append (h2.append (.next c2 e2 (.stop c3)))) (by unfold move; omega)

/-- Park the left register on top of the exhausted left tape. Its mark
moves from the carry to the held count and the right names are returned. -/
private theorem dropSpan (x : BitVec p) (a b f e r : Tape) (na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.pop .drop, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], Dict.entry x, r, q, o⟩ ≤ K) :
    Span step cells K ⟨.pop .drop, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], Dict.entry x, r, q, o⟩ (move p)
      ⟨.pop .return, p, 0, na, nb, ne+1, np, g, a, b, f, Dict.entry x ++ e, [], [], r, q, o⟩ := by
  have h1 : Span step cells K ⟨.pop .drop, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], Dict.entry x, r, q, o⟩
      (p+1) ⟨.push .drop, 0, p, na, nb, ne, np, g+1, a, b, f, e, ((word x).reverse.map Dict.copy), [], r, q, o⟩ := by
    have h := popDrop (word x) [] a b f e r 0 (na) (nb) (ne) (np) (g) q o (K := K)
      (by simpa only [entry_copy, ← length_entry x] using le)
    simpa only [entry_copy, length_entry x, Nat.zero_add, List.append_nil] using h
  have h2 : Span step cells K ⟨.push .drop, 0, p, na, nb, ne, np, g+1, a, b, f, e, ((word x).reverse.map Dict.copy), [], r, q, o⟩
      p ⟨.push .drop, p, 0, na, nb, ne, np, g+1, a, b, f, Dict.entry x ++ e, [], [], r, q, o⟩ := by
    have h := pushDrop ((word x).reverse.map Dict.copy) a b f e [] r 0 0 (na) (nb) (ne) (np) (g+1) q o (K := K)
      (by simpa only [List.length_map, List.length_reverse, length_entry x, Nat.zero_add] using
        h1.bound h1.run (Nat.le_refl _))
    rw [turn] at h
    simpa only [List.length_map, List.length_reverse, length_entry x, Nat.zero_add, List.append_nil, file_cons] using h
  have c2 := h2.bound h2.run (Nat.le_refl _)
  have e2 : step ⟨.push .drop, p, 0, na, nb, ne, np, g+1, a, b, f, Dict.entry x ++ e, [], [], r, q, o⟩ =
      some ⟨.pop .return, p, 0, na, nb, ne+1, np, g, a, b, f, Dict.entry x ++ e, [], [], r, q, o⟩ := rfl
  have c3 : cells ⟨.pop .return, p, 0, na, nb, ne+1, np, g, a, b, f, Dict.entry x ++ e, [], [], r, q, o⟩ ≤ K := by
    have := c2
    simp only [cells] at this ⊢
    omega
  exact Span.retime (h1.append (h2.append (.next c2 e2 (.stop c3)))) (by unfold move; omega)

/-- Return one parked right name onto the right dictionary. Its mark
moves from the parked to the right count. -/
private theorem returnSpan (x : BitVec p) (a b f e l r : Tape) (na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.pop .return, p, 0, na, nb, ne, np+1, g, a, b, Dict.entry x ++ f, e, [], l, r, q, o⟩ ≤ K) :
    Span step cells K ⟨.pop .return, p, 0, na, nb, ne, np+1, g, a, b, Dict.entry x ++ f, e, [], l, r, q, o⟩ (move p)
      ⟨.pop .return, p, 0, na, nb+1, ne, np, g, a, Dict.entry x ++ b, f, e, [], l, r, q, o⟩ := by
  have h1 : Span step cells K ⟨.pop .return, p, 0, na, nb, ne, np+1, g, a, b, Dict.entry x ++ f, e, [], l, r, q, o⟩
      (p+1) ⟨.push .return, 0, p, na, nb, ne, np+1, g, a, b, f, e, ((word x).reverse.map Dict.copy), l, r, q, o⟩ := by
    have h := popReturn (word x) f [] a b e l r 0 (na) (nb) (ne) (np) (g) q o (K := K)
      (by simpa only [entry_copy, ← length_entry x] using le)
    simpa only [entry_copy, length_entry x, Nat.zero_add, List.append_nil] using h
  have h2 : Span step cells K ⟨.push .return, 0, p, na, nb, ne, np+1, g, a, b, f, e, ((word x).reverse.map Dict.copy), l, r, q, o⟩
      p ⟨.push .return, p, 0, na, nb, ne, np+1, g, a, Dict.entry x ++ b, f, e, [], l, r, q, o⟩ := by
    have h := pushReturn ((word x).reverse.map Dict.copy) a b f e l r 0 0 (na) (nb) (ne) (np+1) (g) q o (K := K)
      (by simpa only [List.length_map, List.length_reverse, length_entry x, Nat.zero_add] using
        h1.bound h1.run (Nat.le_refl _))
    rw [turn] at h
    simpa only [List.length_map, List.length_reverse, length_entry x, Nat.zero_add, List.append_nil, file_cons] using h
  have c2 := h2.bound h2.run (Nat.le_refl _)
  have e2 : step ⟨.push .return, p, 0, na, nb, ne, np+1, g, a, Dict.entry x ++ b, f, e, [], l, r, q, o⟩ =
      some ⟨.pop .return, p, 0, na, nb+1, ne, np, g, a, Dict.entry x ++ b, f, e, [], l, r, q, o⟩ := rfl
  have c3 : cells ⟨.pop .return, p, 0, na, nb+1, ne, np, g, a, Dict.entry x ++ b, f, e, [], l, r, q, o⟩ ≤ K := by
    have := c2
    simp only [cells] at this ⊢
    omega
  exact Span.retime (h1.append (h2.append (.next c2 e2 (.stop c3)))) (by unfold move; omega)

/-- Recall one exhausted left name onto the left dictionary. Its mark
moves from the held to the left count. -/
private theorem recallSpan (x : BitVec p) (a b f e l r : Tape) (na nb ne np g : Nat) (q : Probe.State)
    (o : List Bool) {K : Nat}
    (le : cells ⟨.pop .recall, p, 0, na, nb, ne+1, np, g, a, b, f, Dict.entry x ++ e, [], l, r, q, o⟩ ≤ K) :
    Span step cells K ⟨.pop .recall, p, 0, na, nb, ne+1, np, g, a, b, f, Dict.entry x ++ e, [], l, r, q, o⟩ (move p)
      ⟨.pop .recall, p, 0, na+1, nb, ne, np, g, Dict.entry x ++ a, b, f, e, [], l, r, q, o⟩ := by
  have h1 : Span step cells K ⟨.pop .recall, p, 0, na, nb, ne+1, np, g, a, b, f, Dict.entry x ++ e, [], l, r, q, o⟩
      (p+1) ⟨.push .recall, 0, p, na, nb, ne+1, np, g, a, b, f, e, ((word x).reverse.map Dict.copy), l, r, q, o⟩ := by
    have h := popRecall (word x) e [] a b f l r 0 (na) (nb) (ne) (np) (g) q o (K := K)
      (by simpa only [entry_copy, ← length_entry x] using le)
    simpa only [entry_copy, length_entry x, Nat.zero_add, List.append_nil] using h
  have h2 : Span step cells K ⟨.push .recall, 0, p, na, nb, ne+1, np, g, a, b, f, e, ((word x).reverse.map Dict.copy), l, r, q, o⟩
      p ⟨.push .recall, p, 0, na, nb, ne+1, np, g, Dict.entry x ++ a, b, f, e, [], l, r, q, o⟩ := by
    have h := pushRecall ((word x).reverse.map Dict.copy) a b f e l r 0 0 (na) (nb) (ne+1) (np) (g) q o (K := K)
      (by simpa only [List.length_map, List.length_reverse, length_entry x, Nat.zero_add] using
        h1.bound h1.run (Nat.le_refl _))
    rw [turn] at h
    simpa only [List.length_map, List.length_reverse, length_entry x, Nat.zero_add, List.append_nil, file_cons] using h
  have c2 := h2.bound h2.run (Nat.le_refl _)
  have e2 : step ⟨.push .recall, p, 0, na, nb, ne+1, np, g, Dict.entry x ++ a, b, f, e, [], l, r, q, o⟩ =
      some ⟨.pop .recall, p, 0, na+1, nb, ne, np, g, Dict.entry x ++ a, b, f, e, [], l, r, q, o⟩ := rfl
  have c3 : cells ⟨.pop .recall, p, 0, na+1, nb, ne, np, g, Dict.entry x ++ a, b, f, e, [], l, r, q, o⟩ ≤ K := by
    have := c2
    simp only [cells] at this ⊢
    omega
  exact Span.retime (h1.append (h2.append (.next c2 e2 (.stop c3)))) (by unfold move; omega)

/-! ### The query inside a pair -/

private theorem left_back (x y : BitVec p) : (Probe.key x y).map keep = (Dict.entry x).reverse := by
  have h : (word x).reverse.length ≤ (word y).reverse.length := by simp [length_word]
  show (((word x).reverse.zip (word y).reverse).map fun z => (z.1,z.1)) = _
  rw [show (fun z : Bool × Bool => (z.1,z.1)) = Dict.copy ∘ Prod.fst from rfl, ← List.map_map,
    List.map_fst_zip h, List.map_reverse]
  rfl

private theorem right_back (x y : BitVec p) : (Probe.key x y).map other = (Dict.entry y).reverse := by
  have h : (word y).reverse.length ≤ (word x).reverse.length := by simp [length_word]
  show (((word x).reverse.zip (word y).reverse).map fun z => (z.2,z.2)) = _
  rw [show (fun z : Bool × Bool => (z.2,z.2)) = Dict.copy ∘ Prod.snd from rfl, ← List.map_map,
    List.map_snd_zip h, List.map_reverse]
  rfl

theorem file_nil : Dict.file ([] : List (BitVec p)) = [] := rfl

theorem table_cons (es : List (Row p w)) (x : BitVec p) (xs ys : List (BitVec p)) :
    table es (x :: xs) ys = (ys.map (answer es x)) ++ table es xs ys := List.flatMap_cons

/-- Pop both registers in lockstep onto the query; the last transition
launches the probe on the formed word. -/
private theorem formAux (u v : Word) (h : u.length = v.length) (na nb ne np g : Nat) (a b f e : Tape)
    (o : List Bool) {K : Nat} : ∀ (q : Probe.State) (c : Nat),
    cells ⟨.form, c, 0, na, nb, ne, np, g, a, b, f, e, [], u.map Dict.copy, v.map Dict.copy, q, o⟩ ≤ K →
    Span step cells K ⟨.form, c, 0, na, nb, ne, np, g, a, b, f, e, [], u.map Dict.copy, v.map Dict.copy, q, o⟩
      (u.length+1)
      ⟨.ask, c, 0, na, nb, ne, np, g, a, b, f, e, [], [], [],
        launch {q with query := u.reverse.zip v.reverse ++ q.query}, o⟩ := by
  induction u generalizing v with
  | nil =>
    have e0 : v = [] := by
      cases v with
      | nil => rfl
      | cons w v => simp at h
    subst e0
    intro q c le
    have zz : ([].reverse.zip ([] : Word).reverse ++ q.query : Probe.Tape) = q.query := rfl
    have eta : launch {q with query := q.query} = launch q := rfl
    have first : step ⟨.form, c, 0, na, nb, ne, np, g, a, b, f, e, [], [], [], q, o⟩ =
        some ⟨.ask, c, 0, na, nb, ne, np, g, a, b, f, e, [], [], [], launch q, o⟩ := rfl
    have c0 : cells ⟨.ask, c, 0, na, nb, ne, np, g, a, b, f, e, [], [], [], launch q, o⟩ =
        cells ⟨.form, c, 0, na, nb, ne, np, g, a, b, f, e, [], [], [], q, o⟩ := rfl
    simp only [List.map_nil, List.length_nil, zz, eta]
    exact .next le first (.stop (c0 ▸ le))
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      have h' : u.length = v.length := by simpa using h
      intro q c le
      have first : step ⟨.form, c, 0, na, nb, ne, np, g, a, b, f, e, [], (x,x) :: u.map Dict.copy,
          (y,y) :: v.map Dict.copy, q, o⟩ =
        some ⟨.form, c, 0, na, nb, ne, np, g, a, b, f, e, [], u.map Dict.copy, v.map Dict.copy,
          {q with query := (x,y) :: q.query}, o⟩ := rfl
      have pce : Probe.cells {q with query := (x,y) :: q.query} = Probe.cells q + 2 := by
        simp only [Probe.cells, List.length_cons]
        omega
      have c0 : cells ⟨.form, c, 0, na, nb, ne, np, g, a, b, f, e, [], u.map Dict.copy, v.map Dict.copy,
          {q with query := (x,y) :: q.query}, o⟩ ≤ K := by
        have := le
        simp only [cells, List.length_cons, List.length_map, pce] at this ⊢
        omega
      rw [List.length_cons, List.reverse_cons, List.reverse_cons,
        List.zip_append (by simp [List.length_reverse, h']),
        show [x].zip [y] = [(x,y)] from rfl, List.append_assoc, List.singleton_append]
      exact .next le first (ih v h' {q with query := (x,y) :: q.query} c c0)

/-- Pop the restored query in lockstep back onto both registers. -/
private theorem backAux (qs : Tape) (na nb ne np g : Nat) (a b f e : Tape) (q : Probe.State)
    (o : List Bool) {K : Nat} : ∀ (l r : Tape) (c : Nat),
    cells ⟨.back, c, 0, na, nb, ne, np, g, a, b, f, e, [], (qs.map keep).reverse ++ l,
      (qs.map other).reverse ++ r, {q with query := []}, o⟩ ≤ K →
    Span step cells K ⟨.back, c, 0, na, nb, ne, np, g, a, b, f, e, [], l, r, {q with query := qs}, o⟩
      qs.length
      ⟨.back, c, 0, na, nb, ne, np, g, a, b, f, e, [], (qs.map keep).reverse ++ l,
        (qs.map other).reverse ++ r, {q with query := []}, o⟩ := by
  induction qs with
  | nil =>
    intro l r c le
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil]
    exact .stop le
  | cons z qs ih =>
    obtain ⟨x,y⟩ := z
    intro l r c le
    have first : step ⟨.back, c, 0, na, nb, ne, np, g, a, b, f, e, [], l, r, {q with query := (x,y) :: qs}, o⟩ =
        some ⟨.back, c, 0, na, nb, ne, np, g, a, b, f, e, [], (x,x) :: l, (y,y) :: r, {q with query := qs}, o⟩ := rfl
    have end1 : ((qs.map keep).reverse ++ keep (x,y) :: l : Tape) = (((x,y) :: qs).map keep).reverse ++ l := by
      simp [List.map_cons, keep]
    have end2 : ((qs.map other).reverse ++ other (x,y) :: r : Tape) = (((x,y) :: qs).map other).reverse ++ r := by
      simp [List.map_cons, other]
    have le' := le
    rw [← end1, ← end2] at le'
    have pce : Probe.cells {q with query := (x,y) :: qs} =
        Probe.cells {q with query := []} + 2*((x,y) :: qs).length := by
      simp only [Probe.cells, List.length_cons, List.length_nil]
      omega
    have c0 : cells ⟨.back, c, 0, na, nb, ne, np, g, a, b, f, e, [], l, r, {q with query := (x,y) :: qs}, o⟩ ≤ K := by
      have := le
      simp only [cells, List.length_map, List.length_reverse, List.length_cons, List.length_append, pce] at this ⊢
      omega
    rw [List.length_cons, ← end1, ← end2]
    exact .next c0 first (ih ((x,x) :: l) ((y,y) :: r) c le')

/-- The launched probe is the probe started on the formed word. -/
private theorem launch_start (m : Nat) (ts : Probe.Tape) (pc₀ : Probe.Mode) (b₀ : Bool) (x y : BitVec p) :
    launch ⟨pc₀, m, 0, (word x).reverse.zip (word y).reverse, [], ts, [], true, b₀⟩ =
      Probe.start m (Probe.key x y) ts := rfl

/-- Take the right name, ask the pair, record the answer and park the
right name. The answer is the directed occurrence predicate. -/
private theorem iterationSpan (es : List (Row p w)) (x y : BitVec p) (a b f e : Tape) (na nb ne np g : Nat)
    (pc₀ : Probe.Mode) (b₀ : Bool) (o : List Bool) {K : Nat}
    (le : cells ⟨.pop .take, p, 0, na, nb+1, ne, np, g, a, Dict.entry y ++ b, f, e, [], Dict.entry x, [],
      ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩, o⟩ + 1 ≤ K) :
    Span step cells K ⟨.pop .take, p, 0, na, nb+1, ne, np, g, a, Dict.entry y ++ b, f, e, [], Dict.entry x, [],
      ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩, o⟩ (pair es.length p)
      ⟨.pop .take, p, 0, na, nb, ne, np+1, g, a, b, Dict.entry y ++ f, e, [], Dict.entry x, [],
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, answer es x y⟩, answer es x y :: o⟩ := by
  have ht := Query.tape_length es
  have t := takeSpan y a b f e (Dict.entry x) na nb ne np g
    ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩ o
    (K := K) (Nat.le_of_succ_le le)
  have ct := t.bound t.run (Nat.le_refl _)
  have qe : cells ⟨.pop .take, p, 0, na, nb+1, ne, np, g, a, Dict.entry y ++ b, f, e, [], Dict.entry x, [],
      ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩, o⟩ =
      cells ⟨.form, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], Dict.entry x, Dict.entry y,
      ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩, o⟩ := by
    simp only [cells, List.length_append, Dict.length_entry, List.length_nil]
    omega
  -- the query
  have hf : Span step cells K ⟨.form, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], Dict.entry x, Dict.entry y,
        ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩, o⟩ (p+1)
      ⟨.ask, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], [], [],
        Probe.start es.length (Probe.key x y) (Probe.tape (columns es)), o⟩ := by
    have h := formAux (word x) (word y) (by simp [length_word]) na nb ne np (g+1) a b f e o
      ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩ p
      (by simpa only [entry_copy] using Nat.le_of_succ_le (qe ▸ le))
    simpa only [entry_copy, length_entry x, length_entry y, launch_start, List.append_nil] using h
  have ha : Span step cells K ⟨.ask, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], [], [],
        Probe.start es.length (Probe.key x y) (Probe.tape (columns es)), o⟩ (Probe.time es.length p)
      ⟨.ask, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], [], [],
        Probe.finish es.length (Probe.key x y) (Probe.tape (columns es)) (answer es x y), o⟩ :=
    (Probe.directed es x y).lift (g := step) (space := cells) (limit := K)
      (fun u => ⟨.ask, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], [], [], u, o⟩) (by
        intro u hu
        have hK : cells ⟨.form, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], Dict.entry x, Dict.entry y,
            ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩, o⟩ + 1 ≤ K := qe ▸ le
        have hq : Probe.cells ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩ =
            es.length + 2*(es.length*p) + 5 := by
          simp only [Probe.cells, ht, List.length_nil]
          omega
        simp only [cells, Dict.length_entry, List.length_nil, Probe.space, hq] at hK hu ⊢
        omega) (by
        intro u v ev
        simp only [step]
        rw [ev])
  have eb : step ⟨.ask, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], [], [],
        Probe.finish es.length (Probe.key x y) (Probe.tape (columns es)) (answer es x y), o⟩ =
      some ⟨.back, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], [], [],
        Probe.finish es.length (Probe.key x y) (Probe.tape (columns es)) (answer es x y), o⟩ := rfl
  have hb : Span step cells K ⟨.back, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], [], [],
        Probe.finish es.length (Probe.key x y) (Probe.tape (columns es)) (answer es x y), o⟩ p
      ⟨.back, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], Dict.entry x, Dict.entry y,
        ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, answer es x y⟩, o⟩ := by
    have h := backAux (Probe.key x y) na nb ne np (g+1) a b f e
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, answer es x y⟩ o [] [] p (K := K) (by
      rw [left_back, right_back, List.reverse_reverse, List.reverse_reverse, List.append_nil, List.append_nil]
      have pce : Probe.cells ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩ =
          Probe.cells ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, answer es x y⟩ := rfl
      have hK : cells ⟨.form, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], Dict.entry x, Dict.entry y,
          ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩, o⟩ + 1 ≤ K := qe ▸ le
      simp only [cells, Dict.length_entry, List.length_nil, pce] at hK ⊢
      omega)
    simpa only [left_back, right_back, List.reverse_reverse, List.reverse_reverse, List.append_nil,
      List.append_nil, Probe.length_key, Probe.finish] using h
  have eg : step ⟨.back, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], Dict.entry x, Dict.entry y,
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, answer es x y⟩, o⟩ =
      some ⟨.pop .park, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], Dict.entry x, Dict.entry y,
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, answer es x y⟩, answer es x y :: o⟩ := rfl
  have pce : Probe.cells ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩ =
      Probe.cells ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, answer es x y⟩ := rfl
  -- The query leaves the registers and the probe as it found them, so the
  -- pair's allowance covers one further answer bit.
  have cg1 : cells ⟨.back, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], Dict.entry x, Dict.entry y,
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, answer es x y⟩, o⟩ + 1 ≤ K := by
    have hK : cells ⟨.form, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], Dict.entry x, Dict.entry y,
        ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩, o⟩ + 1 ≤ K := qe ▸ le
    simp only [cells, Dict.length_entry, List.length_nil, pce] at hK ⊢
    omega
  have cg : cells ⟨.back, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], Dict.entry x, Dict.entry y,
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, answer es x y⟩, o⟩ ≤ K :=
    Nat.le_of_succ_le cg1
  have cp : cells ⟨.pop .park, p, 0, na, nb, ne, np, g+1, a, b, f, e, [], Dict.entry x, Dict.entry y,
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, answer es x y⟩, answer es x y :: o⟩ ≤ K := by
    have := cg1
    simp only [cells, List.length_cons] at this ⊢
    omega
  have pk := parkSpan y a b f e (Dict.entry x) na nb ne np g
    ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, answer es x y⟩ (answer es x y :: o)
    (K := K) cp
  exact Span.retime ((t.append (hf.append (ha.append (.next (ha.bound ha.run (Nat.le_refl _)) eb
    (hb.append (.next cg eg (.stop cp))))))).append pk) (by
    simp only [pair, move, Nat.zero_add]
    omega)

/-! ### Rows, the dictionary and the whole sweep -/

/-- One row of answers: the right dictionary is consumed onto the parked
tape. The latest answer is on top. -/
private theorem innerAux (es : List (Row p w)) (x : BitVec p) (ys : List (BitVec p)) (na ne g : Nat)
    (a e : Tape) {K : Nat} : ∀ (np : Nat) (f₀ : Tape) (pc₀ : Probe.Mode) (b₀ : Bool) (o : List Bool),
    cells ⟨.pop .take, p, 0, na, ys.length, ne, np, g, a, Dict.file ys, f₀, e, [], Dict.entry x, [],
      ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩, o⟩ + ys.length ≤ K →
    Span step cells K ⟨.pop .take, p, 0, na, ys.length, ne, np, g, a, Dict.file ys, f₀, e, [], Dict.entry x, [],
      ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩, o⟩ (ys.length * pair es.length p + 1)
      ⟨.pop .drop, p, 0, na, 0, ne, np + ys.length, g, a, [], Dict.file ys.reverse ++ f₀, e, [], Dict.entry x, [],
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, (ys.map (answer es x)).reverse ++ o⟩ := by
  induction ys with
  | nil =>
    intro np f₀ pc₀ b₀ o le
    simp only [List.length_nil, file_nil, List.reverse_nil, List.nil_append] at le ⊢
    have first : step ⟨.pop .take, p, 0, na, 0, ne, np, g, a, [], f₀, e, [], Dict.entry x, [],
        ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩, o⟩ =
        some ⟨.pop .drop, p, 0, na, 0, ne, np, g, a, [], f₀, e, [], Dict.entry x, [],
        ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, o⟩ := rfl
    have c0 : cells ⟨.pop .drop, p, 0, na, 0, ne, np, g, a, [], f₀, e, [], Dict.entry x, [],
        ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, o⟩ =
        cells ⟨.pop .take, p, 0, na, 0, ne, np, g, a, [], f₀, e, [], Dict.entry x, [],
        ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩, o⟩ := rfl
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Nat.zero_mul, Nat.zero_add]
    exact .next le first (.stop (c0 ▸ le))
  | cons y ys ih =>
    intro np f₀ pc₀ b₀ o le
    rw [file_cons, List.length_cons] at le ⊢
    have it := iterationSpan es x y a (Dict.file ys) f₀ e na ys.length ne np g pc₀ b₀ o (K := K) (by
      have := le
      simp only [cells, List.length_append, Dict.length_entry] at this ⊢
      omega)
    have ceq : cells ⟨.pop .take, p, 0, na, ys.length, ne, np+1, g, a, Dict.file ys, Dict.entry y ++ f₀, e, [],
        Dict.entry x, [], ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, answer es x y⟩,
        answer es x y :: o⟩ =
        cells ⟨.pop .take, p, 0, na, ys.length+1, ne, np, g, a, Dict.entry y ++ Dict.file ys, f₀, e, [],
        Dict.entry x, [], ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩, o⟩ + 1 := by
      have pce : Probe.cells ⟨pc₀, es.length, 0, [], [], Probe.tape (columns es), [], true, b₀⟩ =
          Probe.cells ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, answer es x y⟩ := rfl
      simp only [cells, List.length_cons, List.length_append, Dict.length_entry, pce]
      omega
    have ih' := ih (np+1) (Dict.entry y ++ f₀) .done (answer es x y) (answer es x y :: o) (by
      rw [ceq]
      have := le
      simp only [cells, List.length_append, Dict.length_entry] at this
      omega)
    have fend : Dict.file (y :: ys).reverse ++ f₀ = Dict.file ys.reverse ++ (Dict.entry y ++ f₀) := by
      rw [List.reverse_cons, file_append, file_cons, file_nil, List.append_nil, ← List.append_assoc]
    have oend : (((y :: ys).map (answer es x)).reverse ++ o : List Bool) =
        (ys.map (answer es x)).reverse ++ answer es x y :: o := by
      simp [List.map_cons]
    have nend : np + (ys.length + 1) = np + 1 + ys.length := add_succ_comm np ys.length
    rw [fend, oend, nend]
    have teq : pair es.length p + (ys.length * pair es.length p + 1) = (ys.length + 1) * pair es.length p + 1 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Span.retime (it.append ih') teq

/-- One row of answers for a left name in the register. -/
private theorem innerSpan (es : List (Row p w)) (x : BitVec p) (ys : List (BitVec p)) (na ne : Nat)
    (a e : Tape) (o : List Bool) {K : Nat}
    (le : cells ⟨.pop .take, p, 0, na, ys.length, ne, 0, 1, a, Dict.file ys, [], e, [], Dict.entry x, [],
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, o⟩ + ys.length ≤ K) :
    Span step cells K ⟨.pop .take, p, 0, na, ys.length, ne, 0, 1, a, Dict.file ys, [], e, [], Dict.entry x, [],
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, o⟩ (ys.length * pair es.length p + 1)
      ⟨.pop .drop, p, 0, na, 0, ne, ys.length, 1, a, [], Dict.file ys.reverse, e, [], Dict.entry x, [],
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, (ys.map (answer es x)).reverse ++ o⟩ := by
  simpa only [Nat.zero_add, List.append_nil] using innerAux es x ys na ne 1 a e 0 [] .done false o le

theorem file_reverse (y : BitVec p) (ys : List (BitVec p)) (b : Tape) :
    Dict.file (y :: ys).reverse ++ b = Dict.file ys.reverse ++ (Dict.entry y ++ b) := by
  rw [List.reverse_cons, file_append, file_cons, file_nil, List.append_nil, ← List.append_assoc]

/-- The parked right names, top first, return onto the right dictionary
above the names already there. The last one triggers the exit. -/
private theorem returnAux (ws : List (BitVec p)) (na ne : Nat) (a e : Tape) (q : Probe.State) (o : List Bool)
    {K : Nat} : ∀ (b : Tape) (nb : Nat),
    cells ⟨.pop .return, p, 0, na, nb, ne, ws.length, 0, a, b, Dict.file ws, e, [], [], [], q, o⟩ ≤ K →
    Span step cells K ⟨.pop .return, p, 0, na, nb, ne, ws.length, 0, a, b, Dict.file ws, e, [], [], [], q, o⟩
      (ws.length * move p + 1)
      ⟨.pop .load, p, 0, na, nb + ws.length, ne, 0, 0, a, Dict.file ws.reverse ++ b, [], e, [], [], [], park q, o⟩ := by
  induction ws with
  | nil =>
    intro b nb le
    simp only [List.length_nil, List.reverse_nil, file_nil, List.nil_append, Nat.zero_add, Nat.zero_mul] at le ⊢
    have first : step ⟨.pop .return, p, 0, na, nb, ne, 0, 0, a, b, [], e, [], [], [], q, o⟩ =
        some ⟨.pop .load, p, 0, na, nb, ne, 0, 0, a, b, [], e, [], [], [], park q, o⟩ := rfl
    have c0 : cells ⟨.pop .load, p, 0, na, nb, ne, 0, 0, a, b, [], e, [], [], [], park q, o⟩ =
        cells ⟨.pop .return, p, 0, na, nb, ne, 0, 0, a, b, [], e, [], [], [], q, o⟩ := rfl
    exact .next le first (.stop (c0 ▸ le))
  | cons w ws ih =>
    intro b nb le
    rw [file_cons, List.length_cons] at le ⊢
    have r := returnSpan w a b (Dict.file ws) e [] [] na nb ne ws.length 0 q o (K := K) le
    have ih' := ih (Dict.entry w ++ b) (nb+1) (by
      have := r.bound r.run (Nat.le_refl _)
      simp only [cells, List.length_append, Dict.length_entry] at this ⊢
      omega)
    have nend : nb + (ws.length + 1) = nb + 1 + ws.length := add_succ_comm nb ws.length
    rw [file_reverse w ws b, nend]
    have teq : move p + (ws.length * move p + 1) = (ws.length + 1) * move p + 1 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Span.retime (r.append ih') teq

/-- The parked right names return onto the empty right dictionary. -/
private theorem returnLoop (ws : List (BitVec p)) (na ne : Nat) (a e : Tape) (q : Probe.State) (o : List Bool)
    {K : Nat}
    (le : cells ⟨.pop .return, p, 0, na, 0, ne, ws.length, 0, a, [], Dict.file ws, e, [], [], [], q, o⟩ ≤ K) :
    Span step cells K ⟨.pop .return, p, 0, na, 0, ne, ws.length, 0, a, [], Dict.file ws, e, [], [], [], q, o⟩
      (ws.length * move p + 1)
      ⟨.pop .load, p, 0, na, ws.length, ne, 0, 0, a, Dict.file ws.reverse, [], e, [], [], [], park q, o⟩ := by
  simpa only [Nat.zero_add, List.append_nil] using returnAux ws na ne a e q o [] 0 le

/-- Every left name gets its row and is parked on the exhausted tape. -/
private theorem outerAux (es : List (Row p w)) (xs ys : List (BitVec p)) {K : Nat} :
    ∀ (ne : Nat) (e : Tape) (o : List Bool),
    cells ⟨.pop .load, p, 0, xs.length, ys.length, ne, 0, 0, Dict.file xs, Dict.file ys, [], e, [], [], [],
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, o⟩ + xs.length * ys.length ≤ K →
    Span step cells K ⟨.pop .load, p, 0, xs.length, ys.length, ne, 0, 0, Dict.file xs, Dict.file ys, [], e, [], [], [],
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, o⟩ (xs.length * row es.length p ys.length)
      ⟨.pop .load, p, 0, 0, ys.length, ne + xs.length, 0, 0, [], Dict.file ys, [], Dict.file xs.reverse ++ e, [], [], [],
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, (table es xs ys).reverse ++ o⟩ := by
  induction xs with
  | nil =>
    intro ne e o le
    simp only [List.length_nil, Nat.zero_mul, file_nil, List.reverse_nil, List.nil_append,
      Nat.add_zero, table, List.flatMap_nil] at le ⊢
    exact .stop le
  | cons x xs ih =>
    intro ne e o le
    rw [file_cons, List.length_cons] at le ⊢
    have ld := loadSpan x (Dict.file xs) (Dict.file ys) [] e [] xs.length ys.length ne 0 0
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩ o (K := K) (by
      have := le
      simp only [cells] at this ⊢
      omega)
    have hmul : ys.length ≤ (xs.length + 1) * ys.length := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have li := innerSpan es x ys xs.length ne (Dict.file xs) e o (K := K) (by
      have hle := le
      simp only [cells, List.length_append, Dict.length_entry] at hle ⊢
      omega)
    have dr := dropSpan x (Dict.file xs) [] (Dict.file ys.reverse) e [] xs.length 0 ne ys.length 0
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩ ((ys.map (answer es x)).reverse ++ o)
      (K := K) (li.bound li.run (Nat.le_refl _))
    have rl := returnLoop ys.reverse xs.length (ne+1) (Dict.file xs) (Dict.entry x ++ e)
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩ ((ys.map (answer es x)).reverse ++ o)
      (K := K) (by
      have := dr.bound dr.run (Nat.le_refl _)
      rw [List.length_reverse]
      exact this)
    rw [List.length_reverse, List.reverse_reverse] at rl
    have ih' := ih (ne+1) (Dict.entry x ++ e) ((ys.map (answer es x)).reverse ++ o) (by
      have hr := rl.bound rl.run (Nat.le_refl _)
      simp only [cells, List.length_append, Dict.length_entry, List.length_map,
        List.length_reverse] at hr ⊢
      have hle := le
      simp only [cells, List.length_append, Dict.length_entry, Nat.add_mul, Nat.one_mul] at hle
      omega)
    have eend : Dict.file (x :: xs).reverse ++ e = Dict.file xs.reverse ++ (Dict.entry x ++ e) :=
      file_reverse x xs e
    have oend : (table es (x :: xs) ys).reverse ++ o =
        (table es xs ys).reverse ++ ((ys.map (answer es x)).reverse ++ o) := by
      rw [table_cons, List.reverse_append, List.append_assoc]
    have nend : ne + (xs.length + 1) = ne + 1 + xs.length := add_succ_comm ne xs.length
    rw [eend, oend, nend]
    have hrow : move p + (ys.length * pair es.length p + 1) + (move p + (ys.length * move p + 1)) =
        row es.length p ys.length := by
      unfold row
      rw [Nat.mul_add]
      omega
    have teq : move p + (ys.length * pair es.length p + 1) + (move p + (ys.length * move p + 1)) +
        xs.length * row es.length p ys.length = (xs.length + 1) * row es.length p ys.length := by
      rw [Nat.add_mul, Nat.one_mul, ← hrow]
      omega
    exact Span.retime (((ld.append li).append (dr.append rl)).append ih') teq

/-- The exhausted left names, top first, return onto the left dictionary. -/
private theorem recallAux (ws : List (BitVec p)) (nb : Nat) (b : Tape) (q : Probe.State) (o : List Bool)
    {K : Nat} : ∀ (na : Nat) (a : Tape),
    cells ⟨.pop .recall, p, 0, na, nb, ws.length, 0, 0, a, b, [], Dict.file ws, [], [], [], q, o⟩ ≤ K →
    Span step cells K ⟨.pop .recall, p, 0, na, nb, ws.length, 0, 0, a, b, [], Dict.file ws, [], [], [], q, o⟩
      (ws.length * move p)
      ⟨.pop .recall, p, 0, na + ws.length, nb, 0, 0, 0, Dict.file ws.reverse ++ a, b, [], [], [], [], [], q, o⟩ := by
  induction ws with
  | nil =>
    intro na a le
    simp only [List.length_nil, List.reverse_nil, file_nil, List.nil_append, Nat.zero_mul] at le ⊢
    exact .stop le
  | cons w ws ih =>
    intro na a le
    rw [file_cons, List.length_cons] at le ⊢
    have r := recallSpan w a b [] (Dict.file ws) [] [] na nb ws.length 0 0 q o (K := K) le
    have ih' := ih (na+1) (Dict.entry w ++ a) (by
      have := r.bound r.run (Nat.le_refl _)
      simp only [cells, List.length_append, Dict.length_entry] at this ⊢
      omega)
    have nend : na + (ws.length + 1) = na + 1 + ws.length := add_succ_comm na ws.length
    rw [file_reverse w ws a, nend]
    have teq : move p + ws.length * move p = (ws.length + 1) * move p := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Span.retime (r.append ih') teq

/-- The whole sweep: one row per left name, the recall of the left
dictionary and the final handover. The halt is the peak. -/
theorem sweep (es : List (Row p w)) (xs ys : List (BitVec p)) :
    Span step cells (space es.length p xs.length ys.length) (start es.length xs ys (Probe.tape (columns es)))
      (time xs.length ys.length p es.length)
      (finish es.length xs ys (Probe.tape (columns es)) (table es xs ys).reverse) := by
  have ht := Query.tape_length es
  have le : cells (start es.length xs ys (Probe.tape (columns es))) + xs.length * ys.length ≤
      space es.length p xs.length ys.length := by
    rw [start_cells es.length xs ys _ ht]
    exact Nat.le_refl _
  have o : Span step cells (space es.length p xs.length ys.length)
      ⟨.pop .load, p, 0, xs.length, ys.length, 0, 0, 0, Dict.file xs, Dict.file ys, [], [], [], [], [],
        ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, []⟩
      (xs.length * row es.length p ys.length)
      ⟨.pop .load, p, 0, 0, ys.length, xs.length, 0, 0, [], Dict.file ys, [], Dict.file xs.reverse, [], [], [],
        ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, (table es xs ys).reverse⟩ := by
    simpa only [Nat.zero_add, List.append_nil] using outerAux es xs ys 0 [] [] le
  have co := o.bound o.run (Nat.le_refl _)
  have e1 : step ⟨.pop .load, p, 0, 0, ys.length, xs.length, 0, 0, [], Dict.file ys, [], Dict.file xs.reverse, [], [], [],
        ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, (table es xs ys).reverse⟩ =
      some ⟨.pop .recall, p, 0, 0, ys.length, xs.length, 0, 0, [], Dict.file ys, [], Dict.file xs.reverse, [], [], [],
        ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, (table es xs ys).reverse⟩ := rfl
  have r : Span step cells (space es.length p xs.length ys.length)
      ⟨.pop .recall, p, 0, 0, ys.length, xs.length, 0, 0, [], Dict.file ys, [], Dict.file xs.reverse, [], [], [],
        ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, (table es xs ys).reverse⟩
      (xs.length * move p)
      ⟨.pop .recall, p, 0, xs.length, ys.length, 0, 0, 0, Dict.file xs, Dict.file ys, [], [], [], [], [],
        ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, (table es xs ys).reverse⟩ := by
    have h := recallAux xs.reverse ys.length (Dict.file ys)
      ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩ (table es xs ys).reverse 0 []
      (K := space es.length p xs.length ys.length) (by
      have ceq : cells ⟨.pop .recall, p, 0, 0, ys.length, xs.reverse.length, 0, 0, [], Dict.file ys, [],
          Dict.file xs.reverse, [], [], [],
          ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, (table es xs ys).reverse⟩ =
        cells ⟨.pop .load, p, 0, 0, ys.length, xs.length, 0, 0, [], Dict.file ys, [],
          Dict.file xs.reverse, [], [], [],
          ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, (table es xs ys).reverse⟩ := by
        simp only [cells, List.length_reverse]
      rw [ceq]
      exact co)
    simpa only [List.length_reverse, List.reverse_reverse, List.append_nil, Nat.zero_add] using h
  have cr := r.bound r.run (Nat.le_refl _)
  have e2 : step ⟨.pop .recall, p, 0, xs.length, ys.length, 0, 0, 0, Dict.file xs, Dict.file ys, [], [], [], [], [],
        ⟨.done, es.length, 0, [], [], Probe.tape (columns es), [], true, false⟩, (table es xs ys).reverse⟩ =
      some (finish es.length xs ys (Probe.tape (columns es)) (table es xs ys).reverse) := rfl
  have cstop : cells (finish es.length xs ys (Probe.tape (columns es)) (table es xs ys).reverse) ≤
      space es.length p xs.length ys.length := cr
  have teq : xs.length * row es.length p ys.length + (xs.length * move p + 1) + 1 =
      time xs.length ys.length p es.length := by
    unfold time
    rw [Nat.mul_add]
    omega
  exact Span.retime ((o.append (.next co e1 r)).append (.next cr e2 (.stop cstop))) teq

/-- The exact run. -/
theorem call (es : List (Row p w)) (xs ys : List (BitVec p)) :
    Run step (start es.length xs ys (Probe.tape (columns es))) (time xs.length ys.length p es.length)
      (finish es.length xs ys (Probe.tape (columns es)) (table es xs ys).reverse) :=
  (sweep es xs ys).run

def eval : Nat → State → State
  | 0, s => s
  | k+1, s => eval k ((step s).getD s)

theorem eval_exact {s t : State} {n : Nat} (r : Run step s n t) : eval n s = t := by
  induction r with
  | nil => rfl
  | next e _ ih => rw [eval,e]; exact ih

/-- The answer stack holds the directed occurrence predicate for every
ordered pair, latest first. -/
theorem table_eq (es : List (Row p w)) (xs ys : List (BitVec p)) :
    (eval (time xs.length ys.length p es.length) (start es.length xs ys (Probe.tape (columns es)))).out =
      (table es xs ys).reverse := by
  rw [eval_exact (call es xs ys)]
  rfl

/-- Each answer is the adapter that the checked search uses on natural names. -/
theorem answer_eq (es : List (Row p w)) (x y : BitVec p) :
    answer es x y = Probe.adj p es.length (columns es) x.toNat y.toNat := by
  unfold answer
  rw [Probe.adj_eq es]

/-- A register or source shorter than the clock stalls the move. -/
theorem stall (c : Nat) (k na nb ne np g : Nat) (b f e v l r : Tape) (q : Probe.State) (o : List Bool) :
    step ⟨.pop .load, c+1, k, na+1, nb, ne, np, g, [], b, f, e, v, l, r, q, o⟩ = none := rfl

/-- Unequal registers stall the formation. -/
theorem form_stall (c k na nb ne np g : Nat) (a b f e v : Tape) (y : Bool) (q : Probe.State) (o : List Bool) :
    step ⟨.form, c, k, na, nb, ne, np, g, a, b, f, e, v, [], (y,false) :: [], q, o⟩ = none := rfl

end URMBitRun.Graph.Sweep

#print axioms URMBitRun.Graph.Sweep.step
#print axioms URMBitRun.Graph.Sweep.cells
#print axioms URMBitRun.Graph.Sweep.halt
#print axioms URMBitRun.Graph.Sweep.keep_copy
#print axioms URMBitRun.Graph.Sweep.turn
#print axioms URMBitRun.Graph.Sweep.file_append
#print axioms URMBitRun.Graph.Sweep.start_cells
#print axioms URMBitRun.Graph.Sweep.loadSpan
#print axioms URMBitRun.Graph.Sweep.takeSpan
#print axioms URMBitRun.Graph.Sweep.parkSpan
#print axioms URMBitRun.Graph.Sweep.dropSpan
#print axioms URMBitRun.Graph.Sweep.returnSpan
#print axioms URMBitRun.Graph.Sweep.recallSpan
#print axioms URMBitRun.Graph.Sweep.formAux
#print axioms URMBitRun.Graph.Sweep.backAux
#print axioms URMBitRun.Graph.Sweep.iterationSpan
#print axioms URMBitRun.Graph.Sweep.innerSpan
#print axioms URMBitRun.Graph.Sweep.returnLoop
#print axioms URMBitRun.Graph.Sweep.outerAux
#print axioms URMBitRun.Graph.Sweep.recallAux
#print axioms URMBitRun.Graph.Sweep.sweep
#print axioms URMBitRun.Graph.Sweep.call
#print axioms URMBitRun.Graph.Sweep.eval_exact
#print axioms URMBitRun.Graph.Sweep.table_eq
#print axioms URMBitRun.Graph.Sweep.answer_eq
#print axioms URMBitRun.Graph.Sweep.stall
#print axioms URMBitRun.Graph.Sweep.form_stall
