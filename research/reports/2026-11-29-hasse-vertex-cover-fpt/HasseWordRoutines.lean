import HasseMount
import HasseWords

/-! Word routines with exact transition counts. Each routine has
its own named stacks, a finite set of states and an exit carrying
the final state. A transducer pops one input bit (or a pair of bits)
per transition, optionally pushes one output bit, and leaves after one
final transition on the empty input. -/
namespace HasseCounting.Stack.Routines

/-- Two named stacks: an input and an output. -/
inductive Two
  | src | dst
  deriving DecidableEq

def two (x y : List Bool) : Store Two
  | .src => x
  | .dst => y

@[simp] theorem two_src (x y : List Bool) : two x y .src = x := rfl
@[simp] theorem two_dst (x y : List Bool) : two x y .dst = y := rfl

@[simp] theorem update_two_src (x y v : List Bool) :
    Function.update (two x y) .src v = two v y := by
  funext k
  cases k <;> simp [Function.update,two]

@[simp] theorem update_two_dst (x y v : List Bool) :
    Function.update (two x y) .dst v = two x v := by
  funext k
  cases k <;> simp [Function.update,two]

/-- Three named stacks: two inputs and an output. -/
inductive Three
  | x | y | z
  deriving DecidableEq

def three (a b c : List Bool) : Store Three
  | .x => a
  | .y => b
  | .z => c

@[simp] theorem three_x (a b c : List Bool) : three a b c .x = a := rfl
@[simp] theorem three_y (a b c : List Bool) : three a b c .y = b := rfl
@[simp] theorem three_z (a b c : List Bool) : three a b c .z = c := rfl

@[simp] theorem update_three_x (a b c v : List Bool) :
    Function.update (three a b c) .x v = three v b c := by
  funext k
  cases k <;> simp [Function.update,three]

@[simp] theorem update_three_y (a b c v : List Bool) :
    Function.update (three a b c) .y v = three a v c := by
  funext k
  cases k <;> simp [Function.update,three]

@[simp] theorem update_three_z (a b c v : List Bool) :
    Function.update (three a b c) .z v = three a b v := by
  funext k
  cases k <;> simp [Function.update,three]

variable {Q : Type}

/-- Push an optional bit. -/
def emit {K L : Type} (k : K) : Option Bool → Code K L → Code K L
  | some b, c => .put k b c
  | none, c => c

/-! ### One input -/

/-- Pop the input, update the state and optionally emit one bit. -/
def transduce (δ : Q → Bool → Q × Option Bool) : Routine Two Q Q := fun q =>
  .take .src fun
    | some b => emit .dst (δ q b).2 (.jump (.inl (δ q b).1))
    | none => .jump (.inr q)

/-- Final state and emitted bits, in emission order. -/
def runMap (δ : Q → Bool → Q × Option Bool) : Q → List Bool → Q × List Bool
  | q, [] => (q,[])
  | q, b :: x => ((runMap δ (δ q b).1 x).1,(δ q b).2.toList ++ (runMap δ (δ q b).1 x).2)

theorem execute_emit_two {L : Type} (o : Option Bool) (l : L) (x y : List Bool) :
    execute (emit .dst o (.jump l) : Code Two L) (two x y) = (some l,two x (o.toList ++ y)) := by
  cases o <;> simp [emit,execute]

theorem transduce_trace (δ : Q → Bool → Q × Option Bool) (q : Q) (x y : List Bool) :
    Trace (transduce δ).prog (some (.inl q)) (two x y)
      (some (.inr (runMap δ q x).1)) (two [] ((runMap δ q x).2.reverse ++ y)) (x.length+1) := by
  induction x generalizing q y with
  | nil =>
    refine .step ?_ .refl
    simp [Routine.prog,transduce,execute,runMap]
  | cons b x ih =>
    have e : ((δ q b).2.toList ++ (runMap δ (δ q b).1 x).2).reverse ++ y =
        (runMap δ (δ q b).1 x).2.reverse ++ ((δ q b).2.toList ++ y) := by
      cases (δ q b).2 <;> simp
    simp only [runMap,e]
    refine .step ?_ (ih _ _)
    simp only [Routine.prog,transduce,execute,two_src,List.head?_cons,List.tail_cons,
      update_two_src]
    rw [execute_emit_two]

/-! ### Two inputs in lockstep -/

theorem execute_emit_three {L : Type} (o : Option Bool) (l : L) (a b c : List Bool) :
    execute (emit .z o (.jump l) : Code Three L) (three a b c) =
      (some l,three a b (o.toList ++ c)) := by
  cases o <;> simp [emit,execute]

/-- Pop one bit from each input, update the state and optionally emit. -/
def zip (δ : Q → Bool → Bool → Q × Option Bool) : Routine Three Q Q := fun q =>
  .take .x fun
    | some a => .take .y fun
      | some b => emit .z (δ q a b).2 (.jump (.inl (δ q a b).1))
      | none => .halt
    | none => .jump (.inr q)

def runZip (δ : Q → Bool → Bool → Q × Option Bool) :
    Q → List Bool → List Bool → Q × List Bool
  | q, a :: x, b :: y =>
    ((runZip δ (δ q a b).1 x y).1,(δ q a b).2.toList ++ (runZip δ (δ q a b).1 x y).2)
  | q, _, _ => (q,[])

theorem zip_trace (δ : Q → Bool → Bool → Q × Option Bool) (q : Q) (x y z : List Bool)
    (h : x.length = y.length) :
    Trace (zip δ).prog (some (.inl q)) (three x y z)
      (some (.inr (runZip δ q x y).1)) (three [] [] ((runZip δ q x y).2.reverse ++ z))
      (x.length+1) := by
  induction x generalizing q y z with
  | nil =>
    have : y = [] := by simpa using h.symm
    subst y
    refine .step ?_ .refl
    simp [Routine.prog,zip,execute,runZip]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      have e : ((δ q a b).2.toList ++ (runZip δ (δ q a b).1 x y).2).reverse ++ z =
          (runZip δ (δ q a b).1 x y).2.reverse ++ ((δ q a b).2.toList ++ z) := by
        cases (δ q a b).2 <;> simp
      simp only [runZip,e]
      refine .step ?_ (ih _ _ _ (by simpa using h))
      simp only [Routine.prog,zip,execute,three_x,three_y,List.head?_cons,List.tail_cons,
        update_three_x,update_three_y]
      rw [execute_emit_three]

/-! ### Moving, forking and draining -/

/-- Move with the identity map: the input is reversed onto the output. -/
def pass : Unit → Bool → Unit × Option Bool := fun _ b => ((),some b)

theorem runMap_pass (x : List Bool) : runMap pass () x = ((),x) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [runMap,pass,ih]

theorem move_trace (x y : List Bool) :
    Trace (transduce pass).prog (some (.inl ())) (two x y)
      (some (.inr ())) (two [] (x.reverse ++ y)) (x.length+1) := by
  simpa [runMap_pass] using transduce_trace pass () x y

/-- Remember the last bit read while moving. The bottom bit of a little-endian
word is its most significant bit, so the exit carries the sign. -/
def watch : Bool → Bool → Bool × Option Bool := fun _ b => (b,some b)

theorem runMap_watch (q : Bool) (x : List Bool) :
    runMap watch q x = (x.getLastD q,x) := by
  induction x generalizing q with
  | nil => rfl
  | cons b x ih =>
    rw [runMap,ih,List.getLastD_cons]
    rfl

theorem watch_trace (q : Bool) (x y : List Bool) :
    Trace (transduce watch).prog (some (.inl q)) (two x y)
      (some (.inr (x.getLastD q))) (two [] (x.reverse ++ y)) (x.length+1) := by
  simpa [runMap_watch] using transduce_trace watch q x y

/-- Discard the input, emitting nothing. -/
def discard : Unit → Bool → Unit × Option Bool := fun _ _ => ((),none)

theorem runMap_discard (x : List Bool) : runMap discard () x = ((),[]) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [runMap,discard,ih]

theorem drain_trace (x y : List Bool) :
    Trace (transduce discard).prog (some (.inl ())) (two x y)
      (some (.inr ())) (two [] y) (x.length+1) := by
  simpa [runMap_discard] using transduce_trace discard () x y

/-- Pop one bit and push images of it on two stacks. -/
def fork (f g : Bool → Bool) : Routine Three Unit Unit := fun _ =>
  .take .x fun
    | some b => .put .y (f b) (.put .z (g b) (.jump (.inl ())))
    | none => .jump (.inr ())

theorem fork_trace (f g : Bool → Bool) (x u v : List Bool) :
    Trace (fork f g).prog (some (.inl ())) (three x u v) (some (.inr ()))
      (three [] ((x.map f).reverse ++ u) ((x.map g).reverse ++ v)) (x.length+1) := by
  induction x generalizing u v with
  | nil =>
    refine .step ?_ .refl
    simp [Routine.prog,fork,execute]
  | cons b x ih =>
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons]
    refine .step ?_ (ih _ _)
    simp [Routine.prog,fork,execute]

end HasseCounting.Stack.Routines
