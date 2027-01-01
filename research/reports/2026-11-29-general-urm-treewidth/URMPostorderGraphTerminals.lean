import URMPostorderTerminalSearch
import URMPostorderTrialService

/-!
Depth-first terminal enumeration. One unary stack counts the unassigned
positions, and two synchronized bit stacks hold the choices, last on top.
A leaf offers those stacks to a client and takes one reply bit. Decoding,
the payload of a success and the offer count are observations only.
-/
set_option autoImplicit false

namespace URMBitRun.Graph.Terminals
open URMSeparator.TerminalSearch

abbrev Stack := List (Option Bool)

inductive Mode where
  | down | up | hit
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  todo : Nat
  stack : Stack
  deriving DecidableEq, Repr

def start (n : Nat) : State := ⟨.down, n, []⟩

/-- Two mode bits. A position is either a unary mark or a pair of bits. -/
def cells (s : State) := s.todo + 2 * s.stack.length + 2

/-- Only a leaf reads the reply. Failure at the root halts with the
unary stack restored. Success retains the complete assignment. -/
def step (yes : Bool) : State → Option State
  | ⟨.down, n+1, w⟩ => some ⟨.down, n, some true :: w⟩
  | ⟨.down, 0, w⟩ => some ⟨if yes then .hit else .up, 0, w⟩
  | ⟨.up, n, some true :: w⟩ => some ⟨.down, n, some false :: w⟩
  | ⟨.up, n, some false :: w⟩ => some ⟨.down, n, none :: w⟩
  | ⟨.up, n, none :: w⟩ => some ⟨.up, n+1, w⟩
  | _ => none

def offers : State → Nat
  | ⟨.down, 0, _⟩ => 1
  | _ => 0

variable {α : Type}

/-- External reply at a leaf. Implementing the client is a separate cost. -/
def drive (f : Stack → Option α) (s : State) : Option State :=
  match s with
  | ⟨.down, 0, w⟩ => step (f w).isSome s
  | _ => step false s

theorem conservation (b : Bool) (s t : State) (e : step b s = some t) :
    t.todo + t.stack.length = s.todo + s.stack.length := by
  unfold step at e
  split at e <;> simp only [Option.some.injEq, reduceCtorEq] at e
  all_goals first | contradiction | (subst t; simp only [List.length_cons] <;> omega)

variable {f : Stack → Option α} {s t u : State} {k l a b : Nat}

theorem peak {n : Nat} (h : Run (drive f) (start n) k t) : cells t ≤ 2*n+2 := by
  have h' := h.conserve (fun x => x.todo + x.stack.length) (by
    intro x y e
    unfold drive at e
    split at e <;> exact Nat.le_of_eq (conservation _ _ _ e))
  simp only [start, List.length_nil] at h'
  unfold cells
  omega

/-- The last index counts leaf offers without maintaining another tape. -/
inductive Trace (f : Stack → Option α) : State → Nat → State → Nat → Prop where
  | nil (s : State) : Trace f s 0 s 0
  | next {s t u : State} {k a : Nat} : drive f s = some t →
      Trace f t k u a → Trace f s (k+1) u (a + offers s)

theorem Trace.run (h : Trace f s k t a) : Run (drive f) s k t := by
  induction h with
  | nil => exact .nil _
  | next e _ ih => exact .next e ih

theorem Trace.append (h : Trace f s k t a) (g : Trace f t l u b) :
    Trace f s (k+l) u (a+b) := by
  induction h with
  | nil => simpa using g
  | next e _ ih =>
    rw [Nat.succ_add, Nat.add_right_comm _ (offers _) b]
    exact .next e (ih g)

theorem Trace.one (e : drive f s = some t) : Trace f s 1 t (offers s) := by
  simpa using Trace.next e (.nil _)

/-- A repeated vertex gets the last choice, as in the logical walk. -/
def put (q : Mark) (x : Nat) (c : Option Bool) : Mark := fun v => if v = x then c else q v

def paint : List Nat → Mark → Stack → Mark
  | x :: xs, q, c :: cs => paint xs (put q x c) cs
  | _, q, _ => q

def decode (W : List Nat) (w : Stack) : Mark :=
  paint W (fun _ => some true) w.reverse

/-- Failure explores the entire subtree. At success the retained stack
yields exactly the returned payload. -/
def Result (f : Stack → Option α) (n : Nat) (w : Stack) (r : Nat × Option α) : Prop :=
  ∃ k t, Trace f ⟨.down, n, w⟩ k t r.1 ∧ k+2 ≤ 3*r.1+n ∧
    match r.2 with
    | none => t = ⟨.up, n, w⟩ ∧ k+2 = 3*r.1 ∧ r.1 = 3^n
    | some z => ∃ v, t = ⟨.hit, 0, v⟩ ∧ f v = some z

private def first (r : Nat × Option α) (s : Unit → Nat × Option α) : Nat × Option α :=
  match r.2 with
  | some _ => r
  | none =>
    let t := s ()
    (r.1 + t.1, t.2)

private theorem leaf (f : Stack → Option α) (w : Stack) : Result f 0 w (1, f w) := by
  cases h : f w with
  | none =>
    refine ⟨1, ⟨.up, 0, w⟩, .one ?_, Nat.le_refl 3, rfl, rfl, rfl⟩
    simp [drive, h, step]
  | some z =>
    refine ⟨1, ⟨.hit, 0, w⟩, .one ?_, Nat.le_refl 3, w, rfl, h⟩
    simp [drive, h, step]

private theorem fork {n : Nat} {w : Stack} {x y z : Nat × Option α}
    (hx : Result f n (some true :: w) x) (hy : Result f n (some false :: w) y)
    (hz : Result f n (none :: w) z) :
    Result f (n+1) w (first x fun _ => first y fun _ => z) := by
  obtain ⟨i, a, ha, ba, ea⟩ := hx
  have ab : Trace f ⟨.down, n+1, w⟩ (i+1) a x.1 := .next rfl ha
  rcases x with ⟨u, _ | x⟩
  · change a = ⟨.up, n, some true :: w⟩ ∧ i+2 = 3*u ∧ u = 3^n at ea
    obtain ⟨rfl, ei, eu⟩ := ea
    obtain ⟨j, b, hb, bb, eb⟩ := hy
    have bc : Trace f ⟨.up, n, some true :: w⟩ (j+1) b y.1 := .next rfl hb
    have ac := ab.append bc
    rcases y with ⟨v, _ | y⟩
    · change b = ⟨.up, n, some false :: w⟩ ∧ j+2 = 3*v ∧ v = 3^n at eb
      obtain ⟨rfl, ej, ev⟩ := eb
      obtain ⟨k, c, hc, bc', ec⟩ := hz
      have cd : Trace f ⟨.up, n, some false :: w⟩ (k+1) c z.1 := .next rfl hc
      have ad := ac.append cd
      rcases z with ⟨r, _ | z⟩
      · change c = ⟨.up, n, none :: w⟩ ∧ k+2 = 3*r ∧ r = 3^n at ec
        obtain ⟨rfl, ek, er⟩ := ec
        have last : Trace f ⟨.up, n, none :: w⟩ 1 ⟨.up, n+1, w⟩ 0 := .one rfl
        change Result f (n+1) w (u+(v+r), none)
        rw [← Nat.add_assoc]
        refine ⟨_, _, ad.append last, ?_, rfl, ?_, ?_⟩ <;> simp only [Nat.pow_succ] <;> omega
      · change Result f (n+1) w (u+(v+r), some z)
        rw [← Nat.add_assoc]
        refine ⟨_, _, ad, ?_, ec⟩
        change k+2 ≤ 3*r+n at bc'
        change _ + 2 ≤ 3*(u+v+r)+(n+1)
        omega
    · change Result f (n+1) w (u+v, some y)
      refine ⟨_, _, ac, ?_, eb⟩
      change j+2 ≤ 3*v+n at bb
      change _ + 2 ≤ 3*(u+v)+(n+1)
      omega
  · change Result f (n+1) w (u, some x)
    refine ⟨_, _, ab, ?_, ea⟩
    change i+2 ≤ 3*u+n at ba
    change _ + 2 ≤ 3*u+(n+1)
    omega

private theorem subtree (test : Mark → Option α) (W : List Nat) (q : Mark) (w : Stack)
    (hf : ∀ cs : Stack, cs.length = W.length → f (cs.reverse ++ w) = test (paint W q cs)) :
    Result f W.length w (walk test W q) := by
  induction W generalizing q w with
  | nil =>
    have h : f w = test q := by simpa [paint] using hf [] rfl
    rw [walk, ← h]
    exact leaf f w
  | cons x xs ih =>
    have sub (c : Option Bool) :
        Result f xs.length (c :: w) (walk test xs (put q x c)) := by
      apply ih
      intro cs h
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, paint] using
        hf (c :: cs) (by simp only [List.length_cons, h])
    rw [walk]
    exact fork (sub (some true)) (sub (some false)) (sub none)

theorem enumerate (test : Mark → Option α) (W : List Nat) :
    Result (fun w => test (decode W w)) W.length [] (walk test W (fun _ => some true)) := by
  apply subtree
  intro cs _
  simp [decode]

/-- The controller makes the same number of offers as the search and
retains a witness for the same first success. The trial itself is a
client, including the decision to reject on size alone. -/
theorem search (adj : Nat → Nat → Bool) (U W : List Nat) (k : Nat) :
    Result (fun w => trial adj U W k (decode W w)) W.length [] (run adj U W k) :=
  enumerate (trial adj U W k) W

end URMBitRun.Graph.Terminals

#print axioms URMBitRun.Graph.Terminals.step
#print axioms URMBitRun.Graph.Terminals.conservation
#print axioms URMBitRun.Graph.Terminals.peak
#print axioms URMBitRun.Graph.Terminals.Trace.run
#print axioms URMBitRun.Graph.Terminals.Trace.append
#print axioms URMBitRun.Graph.Terminals.enumerate
#print axioms URMBitRun.Graph.Terminals.search
