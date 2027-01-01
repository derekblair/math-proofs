import URMPostorderGraphPort

/-!
First crossing and first occurrence on the flat residual arc tape.
A scan parks the rejected words in reverse word order. Returning them
onto the unread suffix deletes just the first hit. Both searches use
the same two node registers. A crossing test scans the reached stack
twice. A cancellation compares against a single pair.

The recursive fields of Code describe return sites, never an input
stack of calls. A loop jumps back with the same return site. The
clients below use a fixed nesting depth.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Residual
open URMSeparator VertexCut
open Links (Tape node flat num)
open Port (Op Write)
abbrev Edge := Node × Node

inductive Query where
  | cross (xs : Tape)
  | pair (x y : Tape)

inductive Code where
  | move (all : Bool) (w : Write) (i a b : Tape) (k : Tape → Tape → Tape → Code)
  | test (x y : Tape) (k : Bool → Tape → Tape → Code)
  | turn (i o : Tape) (k : Tape → Code)
  | member (x xs via : Tape) (found : Bool) (k : Bool → Tape → Tape → Code)
  | seek (es via : Tape) (q : Query) (k : Bool → Tape → Tape → Tape → Query → Code)
  | walk (todo xs history sink : Tape) (k : Bool → Tape → Tape → Tape → Tape → Code)
  | back (target history path : Tape) (k : Tape → Tape → Code)
  | push (es path : Tape) (k : Tape → Code)
  | round (es src sink : Tape) (r : Nat)
  | drain (r : Nat) (side : Tape)
  | done (yes : Bool) (side : Tape)

open Code

def take (i : Tape) (k : Tape → Tape → Code) : Code :=
  .move false .once i [] [] fun t x _ => k x t

def put (x a : Tape) (k : Tape → Code) : Code :=
  .move true .once x a [] fun _ o _ => k o

def dup (x a : Tape) (k : Tape → Tape → Code) : Code :=
  .move true .twice x [] a fun _ u v => k u v

def clear (x : Tape) (k : Code) : Code :=
  .move true .erase x [] [] fun _ _ _ => k

def probe (x y : Tape) (q : Query) (k : Bool → Tape → Tape → Query → Code) : Code :=
  match q with
  | .cross xs =>
    .member x xs [] false fun a x xs =>
    .member y xs [] false fun b y xs => k (a && !b) x y (.cross xs)
  | .pair v w =>
    .test x v fun a x v =>
    .test y w fun b y w => k (a && b) x y (.pair v w)

def scan (es via : Tape) (q : Query) (k : Bool → Tape → Tape → Tape → Query → Code) : Code :=
  if es.isEmpty then .turn via [] fun t => k false [] [] t q else
  take es fun x ts => take ts fun y rest =>
  probe x y q fun found x y q =>
    if found then .turn via rest fun t => k true x y t q
    else put x via fun u => put y u fun v => .seek rest v q k

def discover (todo xs history sink : Tape) (k : Bool → Tape → Tape → Tape → Tape → Code) : Code :=
  .seek todo [] (.cross xs) fun found x y rest q =>
    match q with
    | .pair .. => .done false []
    | .cross vs =>
      if !found then k false rest vs history sink else
      .test y sink fun hit y sink =>
      dup y vs fun y vs =>
      put y history fun u => put x u fun h =>
      if hit then k true rest vs h sink else .walk rest vs h sink k

def tracePath (target history path : Tape) (k : Tape → Tape → Code) : Code :=
  if history.isEmpty then k target path else
  take history fun x ts => take ts fun y rest =>
  .test y target fun hit y target =>
    if hit then clear target <| put y path fun v =>
      dup x v fun x path => .back x rest path k
    else clear x <| clear y <| .back target rest path k

def augment (es path : Tape) (k : Tape → Code) : Code :=
  if path.isEmpty then k es else
  take path fun x ts => take ts fun y rest =>
  .seek es [] (.pair x y) fun _ a b es q =>
    match q with
    | .cross _ => .done false []
    | .pair x y =>
      clear a <| clear b <| put x es fun u => put y u fun v => .push v rest k

def search (es src sink : Tape) (r : Nat) : Code :=
  dup es [] fun es todo =>
  dup src [] fun src xs =>
  .walk todo xs [] sink fun hit rest xs hist sink =>
  clear rest <|
    if !hit then clear es <| clear hist <| clear src <| clear sink <| .drain r xs
    else clear xs <|
      match r with
      | 0 => clear es <| clear hist <| clear src <| clear sink <| .done false []
      | n+1 =>
        dup sink [] fun sink target =>
        .back target hist [] fun root path =>
        clear root <| .push es path fun rs => .round rs src sink n

def dispatch : Code → Op Code
  | .move all w i a b k => .move all w i a b k
  | .test x y k => .test x y k
  | .turn i o k => .jump (if i.isEmpty then k o else
      .move false .once i o [] fun t v _ => .turn t v k)
  | .member x xs via b k => .jump (if xs.isEmpty then .turn via [] (k b x) else
      take xs fun y rest => .test x y fun a x y =>
      put y via fun v => .member x rest v (b || a) k)
  | .seek es via q k => .jump (scan es via q k)
  | .walk todo xs hist sink k => .jump (discover todo xs hist sink k)
  | .back t hist path k => .jump (tracePath t hist path k)
  | .push es path k => .jump (augment es path k)
  | .round es src sink r => .jump (search es src sink r)
  | .drain 0 xs => .jump (.done true xs)
  | .drain (n+1) xs => .jump (.drain n xs)
  | .done .. => .stop

def step := Port.step dispatch

def Ticks (p : Nat) (s : Code) (n : Nat) (t : Code) :=
  Port.Within dispatch (p+2) s (n * Port.cost (p+2)) t

variable {p m n : Nat} {s t u : Code}

theorem Ticks.le (a : Ticks p s m t) (h : m ≤ n) : Ticks p s n t :=
  Port.Within.weaken a (Nat.mul_le_mul_right _ h)

theorem Ticks.seq (a : Ticks p s m t) (b : Ticks p t n u) : Ticks p s (m+n) u := by
  unfold Ticks
  rw [Nat.add_mul]
  exact Port.Within.thenDo a b

theorem go (h : dispatch s = .jump t) : Ticks p s 1 t :=
  Port.Within.weaken (Port.jump h) (by simp [Port.cost])

theorem single (x : Node) (i a : Tape) (k : Tape → Tape → Tape → Code) :
    Ticks p (.move false .once (node p x ++ i) a [] k) 1 (k i (node p x ++ a) []) := by
  unfold Ticks
  rw [Nat.one_mul]
  exact Port.block (x := node p x) (i := i) (a := a) (b := []) (w := .once) (k := k)
    rfl (Links.length_node ..)

theorem get (x : Node) (i : Tape) (k : Tape → Tape → Code) :
    Ticks p (take (node p x ++ i) k) 1 (k (node p x) i) := by
  simpa only [take,List.append_nil] using single (p := p) x i [] (fun t a _ => k a t)

theorem place (x : Node) (a : Tape) (k : Tape → Code) :
    Ticks p (put (node p x) a k) 1 (k (node p x ++ a)) := by
  unfold Ticks
  rw [Nat.one_mul,show Port.cost (p+2) = Port.cost (node p x).length by rw [Links.length_node]]
  exact Port.whole (x := node p x) (a := a) (b := []) (w := .once) (k := fun _ v _ => k v) rfl

theorem copy (x : Tape) (a : Tape) (k : Tape → Tape → Code) (h : x.length ≤ n*(p+2)) :
    Ticks p (dup x a k) (n+1) (k x (x ++ a)) := by
  have z : Port.Within dispatch (p+2) (dup x a k) (Port.cost x.length) (k (x ++ []) (x ++ a)) :=
    Port.whole (x := x) (a := []) (b := a) (w := .twice) (k := fun _ u v => k u v) rfl
  rw [List.append_nil] at z
  apply z.weaken
  unfold Port.cost
  rw [Nat.succ_mul n, Nat.mul_add n, Nat.mul_left_comm n 2]
  omega

theorem dropTape (x : Tape) (k : Code) (h : x.length ≤ n*(p+2)) :
    Ticks p (clear x k) (n+1) k := by
  apply Port.Within.weaken (Port.whole (x := x) (a := []) (b := []) (w := .erase)
    (k := fun _ _ _ => k) rfl)
  unfold Port.cost
  rw [Nat.succ_mul n, Nat.mul_add n, Nat.mul_left_comm n 2]
  omega

def Fits (p : Nat) (x : Node) := num x < 2^p

theorem compare {x y : Node} (hx : Fits p x) (hy : Fits p y) (k : Bool → Tape → Tape → Code) :
    Ticks p (.test (node p x) (node p y) k) 1 (k (decide (x = y)) (node p x) (node p y)) := by
  have eq : node p x = node p y ↔ x = y :=
    ⟨Links.node_injective hx hy,congrArg _⟩
  have a := Port.test (δ := dispatch) (c := p+2) (s := .test (node p x) (node p y) k)
    (x := node p x) (y := node p y) (k := k) rfl (by simp [Links.length_node])
  rw [Links.length_node,decide_eq_decide.mpr eq] at a
  simpa only [Ticks,Nat.one_mul] using a

def words (p : Nat) (xs : List Node) := xs.flatMap (node p)

theorem cons (x : Node) (xs : List Node) :
    words p (x::xs) = node p x ++ words p xs := List.flatMap_cons

theorem length (xs : List Node) : (words p xs).length = xs.length*(p+2) := by
  induction xs with
  | nil => simp [words]
  | cons x xs ih =>
    rw [cons,List.length_append,Links.length_node,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem nonempty (x : Node) (t : Tape) : (node p x ++ t).isEmpty = false := by
  apply List.isEmpty_eq_false_iff.mpr
  intro h
  have a := congrArg List.length h
  simp [Links.length_node] at a

theorem rewind (xs : List Node) (o : Tape) (k : Tape → Code) :
    Ticks p (.turn (words p xs) o k) (2*xs.length+1) (k (words p xs.reverse ++ o)) := by
  induction xs generalizing o with
  | nil => exact go rfl
  | cons x xs ih =>
    have eq : words p (x::xs).reverse ++ o = words p xs.reverse ++ (node p x ++ o) := by
      simp [words,List.reverse_cons]
    rw [eq,cons,List.length_cons]
    refine Ticks.le (Ticks.seq (n := 1+(2*xs.length+1)) (go rfl) ?_) ?_
    · rw [nonempty,ite_eq_right (by decide)]
      exact (single x (words p xs) o _).seq (ih _)
    · omega

def OK (p : Nat) (xs : List Node) := ∀ x ∈ xs, Fits p x

theorem lookupAux (x : Node) (xs via : List Node) (b : Bool) (k : Bool → Tape → Tape → Code)
    (hx : Fits p x) (h : OK p xs) :
    Ticks p (.member (node p x) (words p xs) (words p via) b k)
      (4*xs.length + 2*(xs.length+via.length) + 2)
      (k (b || decide (x ∈ xs)) (node p x) (words p via.reverse ++ words p xs)) := by
  induction xs generalizing via b with
  | nil =>
    simp only [List.not_mem_nil,decide_false,Bool.or_false]
    exact ((go (s := .member (node p x) [] (words p via) b k) rfl).seq
      (rewind via [] _)).le (by simp; omega)
  | cons y ys ih =>
    have hy := h y List.mem_cons_self
    have hh := ih (y::via) (b || decide (x=y)) (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have eq : words p (y::via).reverse ++ words p ys =
        words p via.reverse ++ words p (y::ys) := by simp [words,List.reverse_cons]
    have join : (decide (x=y) || decide (x ∈ ys)) = decide (x ∈ y :: ys) := by
      apply Bool.eq_iff_iff.mpr; simp
    rw [eq, Bool.or_assoc,join,cons y via] at hh
    rw [cons y ys] at hh ⊢
    refine Ticks.le (Ticks.seq (n := 1+(1+(1+(4*ys.length+2*(ys.length+(y::via).length)+2)))) (go rfl) ?_) ?_
    · rw [nonempty,ite_eq_right (by decide)]
      refine Ticks.seq (n := 1+(1+(4*ys.length+2*(ys.length+(y::via).length)+2))) (get y (words p ys) _) ?_
      refine Ticks.seq (n := 1+(4*ys.length+2*(ys.length+(y::via).length)+2)) (compare hx hy _) ?_
      exact (place y (words p via) _).seq hh
    · simp only [List.length_cons]; omega

theorem lookup (x : Node) (xs : List Node) (k : Bool → Tape → Tape → Code)
    (hx : Fits p x) (h : OK p xs) :
    Ticks p (.member (node p x) (words p xs) [] false k)
      (6*xs.length+2) (k (decide (x ∈ xs)) (node p x) (words p xs)) := by
  have a := lookupAux x xs [] false k hx h
  rw [Bool.false_or,List.reverse_nil,List.length_nil] at a
  exact a.le (by omega)

end URMBitRun.Graph.Residual

#print axioms URMBitRun.Graph.Residual.dispatch
#print axioms URMBitRun.Graph.Residual.step
#print axioms URMBitRun.Graph.Residual.Ticks.seq
#print axioms URMBitRun.Graph.Residual.get
#print axioms URMBitRun.Graph.Residual.place
#print axioms URMBitRun.Graph.Residual.copy
#print axioms URMBitRun.Graph.Residual.dropTape
#print axioms URMBitRun.Graph.Residual.compare
#print axioms URMBitRun.Graph.Residual.rewind
#print axioms URMBitRun.Graph.Residual.lookup
