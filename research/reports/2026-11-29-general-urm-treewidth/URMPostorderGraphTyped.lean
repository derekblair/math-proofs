import URMPostorderGraphCompetition

/-!
A typed version of the local recurrence, with separate competition
and ordered products. Relate the actual emitted bit rows to typed
rows by local encoding laws. This does not choose a forest codec.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Typed
open Trial Script
variable {K V : Type} {p w t j h : Nat}

abbrev Rows (K V : Type) := List (K × V)

structure Algebra (K V : Type) (t : Nat) where
  best : V → V → V
  mul : V → V → V
  start : Rows K V
  unary : Unary t → K → Rows K V
  join : K → K → Rows K V

structure Codec (K V : Type) (j : Nat) where
  key : K → BitVec j
  bits : V → Word
  inj : ∀ a b, key a = key b → a = b

def encode (c : Codec K V j) (x : K × V) : Keyed.Entry j := (c.key x.1,c.bits x.2)

def row (c : Codec K V j) (x : K × V) := Keyed.pack (encode c x)

def scale (a : Algebra K V t) (x : V) (ys : Rows K V) : Rows K V :=
  ys.map fun y => (y.1,a.mul x y.2)

def single (a : Algebra K V t) (u : Unary t) (x : K × V) :=
  scale a x.2 (a.unary u x.1)

def pair (a : Algebra K V t) (x y : K × V) :=
  scale a x.2 (scale a y.2 (a.join x.1 y.1))

def put [DecidableEq K] (a : Algebra K V t) (x : K × V) : Rows K V → Rows K V
  | [] => [x]
  | y::ys => if x.1 = y.1 then (y.1,a.best x.2 y.2)::ys else y::put a x ys

def collect [DecidableEq K] (a : Algebra K V t) (xs : Rows K V) := xs.foldr (put a) []

def solve [DecidableEq K] (a : Algebra K V t) : Code p w t → Rows K V
  | .leaf => collect a a.start
  | .add _ i u => collect a ((solve a u).flatMap (single a (.add i)))
  | .drop _ i u => collect a ((solve a u).flatMap (single a (.drop i)))
  | .edge e i k u =>
    collect a ((solve a u).flatMap (single a (.edge i k e.2.1 e.2.2.1 e.2.2.2.toInt)))
  | .join l r => collect a ((solve a l).flatMap fun x => (solve a r).flatMap (pair a x))

def probe [DecidableEq K] (q : K) : Rows K V → Option V
  | [] => none
  | x::xs => if x.1 = q then some x.2 else probe q xs

/-- Local obligations are for single operands or pairs. Holes in
the proposal range are allowed, as are repeated keys. -/
structure Laws (a : Algebra K V t) (c : Codec K V j) (best : Keyed.Best)
    (branch : Keyed.Branch t j) (h : Nat) : Prop where
  compete : ∀ x y, best (c.bits x) (c.bits y) = c.bits (a.best x y)
  leaf : (List.range (2^h)).filterMap (branch .leaf [] []) = a.start.map (encode c)
  one : ∀ u x, (List.range (2^h)).filterMap (branch (.one u) (row c x) []) =
    (single a u x).map (encode c)
  join : ∀ x y, (List.range (2^h)).filterMap (branch .join (row c x) (row c y)) =
    (pair a x y).map (encode c)

variable [DecidableEq K] {a : Algebra K V t} {c : Codec K V j}
  {best : Keyed.Best} {branch : Keyed.Branch t j}

theorem probe_eq (c : Codec K V j) (q : K) (xs : Rows K V) :
    Readout.find (c.key q) (xs.map (encode c)) = (probe q xs).map c.bits := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,Readout.find,probe,ih]
    by_cases eq : x.1 = q
    · simp [encode,eq]
    · simp [encode,eq,mt (c.inj _ _) eq]

variable (law : Laws a c best branch h)
include law

theorem put_eq (x : K × V) (ys : Rows K V) :
    Keyed.put best (encode c x) (ys.map (encode c)) = (put a x ys).map (encode c) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,Keyed.put,put,ih]
    by_cases eq : x.1 = y.1
    · simp [encode,eq,law.compete]
    · simp [encode,eq,mt (c.inj _ _) eq]

theorem collect_eq (xs : Rows K V) :
    (xs.map (encode c)).foldr (Keyed.put best) [] = (collect a xs).map (encode c) := by
  unfold collect
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.foldr_cons,ih,put_eq law,List.foldr_cons]

end URMBitRun.Graph.Typed

#print axioms URMBitRun.Graph.Typed.probe_eq
#print axioms URMBitRun.Graph.Typed.put_eq
#print axioms URMBitRun.Graph.Typed.collect_eq
