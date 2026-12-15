prelude
import Init.Data.List.Lemmas
import Init.ByCases

namespace AffineInit
universe u
structure Ops (M : Type u) where
  add : M → M → M
  neg : M → M
  zero : M
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  comm : ∀ a b, add a b = add b a
  leftZero : ∀ a, add zero a = a
  rightZero : ∀ a, add a zero = a
  negAdd : ∀ a b, neg (add a b) = add (neg a) (neg b)
  negNeg : ∀ a, neg (neg a) = a
  cancel : ∀ a, add a (neg a) = zero

variable {M : Type u}
def step (A : Ops M) (T : M → M) (a b : M) (s : Bool × Bool × M) (c : Nat) :
    Bool × Bool × M :=
  let f := if s.2.1 then b else a
  (!s.1, if c == 2 then !s.2.1 else s.2.1,
    if c == 1 then
      if s.1 then T (T (A.add s.2.2 (A.neg f))) else A.add (T s.2.2) f
    else s.2.2)

def W : List Nat :=
  [0,1,0,1,2,0,1,2,0,1,2,0,1,2,1,0,2,0,1,2,1,0,2,1,0,2,1,0,2,0,1,2]

def total (A : Ops M) : List M → M
  | [] => A.zero
  | x :: xs => A.add x (total A xs)

theorem split (A : Ops M) (p q : List M) :
    total A (p ++ q) = A.add (total A p) (total A q) := by
  induction p with
  | nil => exact (A.leftZero _).symm
  | cons a p ih =>
    change A.add a (total A (p ++ q)) = A.add (A.add a (total A p)) (total A q)
    rw [ih, A.assoc]

theorem swap (A : Ops M) (p q : List M) (a b : M) :
    total A (p ++ a :: b :: q) = total A (p ++ b :: a :: q) := by
  rw [split, split]
  apply congrArg (A.add (total A p))
  change A.add a (A.add b (total A q)) = A.add b (A.add a (total A q))
  rw [← A.assoc, A.comm a b, A.assoc]

theorem cancel (A : Ops M) (p q : List M) (a : M) :
    total A (p ++ a :: A.neg a :: q) = total A (p ++ q) := by
  rw [split, split]
  apply congrArg (A.add (total A p))
  change A.add a (A.add (A.neg a) (total A q)) = total A q
  rw [← A.assoc, A.cancel, A.leftZero]


/-- Exact return, stronger than closure: the first affine offset cancels. -/
theorem w_return (A : Ops M) (T : M → M) (a b x : M)
    (Ta : ∀ u v, T (A.add u v) = A.add (T u) (T v))
    (Tn : ∀ u, T (A.neg u) = A.neg (T u))
    (h3 : ∀ u, T (T (T u)) = u) :
    W.foldl (step A T a b) (false, false, x) =
      (false, false, A.add x (A.add (A.add b (T b)) (T (T b)))) := by
  change (false, false, A.add (T (A.add (T (T (T (A.add (A.add (T (A.add (T (A.add (T (A.add (T (T (T (A.add (A.add (T (T (T (A.add (T (T (A.add (x) (A.neg a)))) (A.neg a))))) b) (A.neg a))))) b)) a)) b)) a) (A.neg b))))) a)) b) = (false, false, A.add x (A.add (A.add b (T b)) (T (T b))))
  apply congrArg (fun q : M => (false, false, q))
  calc
    A.add (T (A.add (T (T (T (A.add (A.add (T (A.add (T (A.add (T (A.add (T (T (T (A.add (A.add (T (T (T (A.add (T (T (A.add (x) (A.neg a)))) (A.neg a))))) b) (A.neg a))))) b)) a)) b)) a) (A.neg b))))) a)) b = total A [x, A.neg (a), A.neg (T a), T b, A.neg (T a), T b, a, T (T b), T a, A.neg (T b), T a, b] := by
      simp only [Ta, Tn, h3, total, A.rightZero, A.assoc]
    _ = total A [x, A.neg (a), A.neg (T a), T b, A.neg (T a), a, T b, T (T b), T a, A.neg (T b), T a, b] := swap A [x, A.neg (a), A.neg (T a), T b, A.neg (T a)] [T (T b), T a, A.neg (T b), T a, b] (T b) (a)
    _ = total A [x, A.neg (a), A.neg (T a), T b, a, A.neg (T a), T b, T (T b), T a, A.neg (T b), T a, b] := swap A [x, A.neg (a), A.neg (T a), T b] [T b, T (T b), T a, A.neg (T b), T a, b] (A.neg (T a)) (a)
    _ = total A [x, A.neg (a), A.neg (T a), a, T b, A.neg (T a), T b, T (T b), T a, A.neg (T b), T a, b] := swap A [x, A.neg (a), A.neg (T a)] [A.neg (T a), T b, T (T b), T a, A.neg (T b), T a, b] (T b) (a)
    _ = total A [x, A.neg (a), a, A.neg (T a), T b, A.neg (T a), T b, T (T b), T a, A.neg (T b), T a, b] := swap A [x, A.neg (a)] [T b, A.neg (T a), T b, T (T b), T a, A.neg (T b), T a, b] (A.neg (T a)) (a)
    _ = total A [x, a, A.neg (a), A.neg (T a), T b, A.neg (T a), T b, T (T b), T a, A.neg (T b), T a, b] := swap A [x] [A.neg (T a), T b, A.neg (T a), T b, T (T b), T a, A.neg (T b), T a, b] (A.neg (a)) (a)
    _ = total A [x, A.neg (T a), T b, A.neg (T a), T b, T (T b), T a, A.neg (T b), T a, b] := cancel A [x] [A.neg (T a), T b, A.neg (T a), T b, T (T b), T a, A.neg (T b), T a, b] (a)
    _ = total A [x, A.neg (T a), T b, A.neg (T a), T b, T a, T (T b), A.neg (T b), T a, b] := swap A [x, A.neg (T a), T b, A.neg (T a), T b] [A.neg (T b), T a, b] (T (T b)) (T a)
    _ = total A [x, A.neg (T a), T b, A.neg (T a), T a, T b, T (T b), A.neg (T b), T a, b] := swap A [x, A.neg (T a), T b, A.neg (T a)] [T (T b), A.neg (T b), T a, b] (T b) (T a)
    _ = total A [x, A.neg (T a), T b, T a, A.neg (T a), T b, T (T b), A.neg (T b), T a, b] := swap A [x, A.neg (T a), T b] [T b, T (T b), A.neg (T b), T a, b] (A.neg (T a)) (T a)
    _ = total A [x, A.neg (T a), T a, T b, A.neg (T a), T b, T (T b), A.neg (T b), T a, b] := swap A [x, A.neg (T a)] [A.neg (T a), T b, T (T b), A.neg (T b), T a, b] (T b) (T a)
    _ = total A [x, T a, A.neg (T a), T b, A.neg (T a), T b, T (T b), A.neg (T b), T a, b] := swap A [x] [T b, A.neg (T a), T b, T (T b), A.neg (T b), T a, b] (A.neg (T a)) (T a)
    _ = total A [x, T b, A.neg (T a), T b, T (T b), A.neg (T b), T a, b] := cancel A [x] [T b, A.neg (T a), T b, T (T b), A.neg (T b), T a, b] (T a)
    _ = total A [x, T b, A.neg (T a), T b, T (T b), T a, A.neg (T b), b] := swap A [x, T b, A.neg (T a), T b, T (T b)] [b] (A.neg (T b)) (T a)
    _ = total A [x, T b, A.neg (T a), T b, T a, T (T b), A.neg (T b), b] := swap A [x, T b, A.neg (T a), T b] [A.neg (T b), b] (T (T b)) (T a)
    _ = total A [x, T b, A.neg (T a), T a, T b, T (T b), A.neg (T b), b] := swap A [x, T b, A.neg (T a)] [T (T b), A.neg (T b), b] (T b) (T a)
    _ = total A [x, T b, T a, A.neg (T a), T b, T (T b), A.neg (T b), b] := swap A [x, T b] [T b, T (T b), A.neg (T b), b] (A.neg (T a)) (T a)
    _ = total A [x, T b, T b, T (T b), A.neg (T b), b] := cancel A [x, T b] [T b, T (T b), A.neg (T b), b] (T a)
    _ = total A [x, T b, T b, T (T b), A.neg (T b), b] := swap A [x] [T (T b), A.neg (T b), b] (T b) (T b)
    _ = total A [x, T b, T (T b), T b, A.neg (T b), b] := swap A [x, T b] [A.neg (T b), b] (T b) (T (T b))
    _ = total A [x, T b, T (T b), b] := cancel A [x, T b, T (T b)] [b] (T b)
    _ = total A [x, T b, b, T (T b)] := swap A [x, T b] [] (T (T b)) (b)
    _ = total A [x, b, T b, T (T b)] := swap A [x] [T (T b)] (T b) (b)
    _ = A.add x (A.add (A.add b (T b)) (T (T b))) := by simp only [total, A.rightZero, A.assoc]

theorem w_closed (A : Ops M) (T : M → M) (a b x : M)
    (Ta : ∀ u v, T (A.add u v) = A.add (T u) (T v))
    (Tn : ∀ u, T (A.neg u) = A.neg (T u))
    (h3 : ∀ u, T (T (T u)) = u)
    (hb : A.add (A.add b (T b)) (T (T b)) = A.zero) :
    W.foldl (step A T a b) (false, false, x) = (false, false, x) := by
  rw [w_return A T a b x Ta Tn h3, hb, A.rightZero]

def legal (z : Bool × Bool) (c : Nat) : Bool :=
  decide (c < 2) || (c == 2 && z.1 == z.2)

def nextTag (z : Bool × Bool) (c : Nat) : Bool × Bool :=
  (!z.1, if c == 2 then !z.2 else z.2)

def legalTrace : Bool × Bool → List Nat → Bool
  | _, [] => true
  | z, c :: cs => legal z c && legalTrace (nextTag z c) cs

theorem w_retained : legalTrace (false, false) W = true := by decide

theorem local_inverse (A : Ops M) (T : M → M) (f z : M)
    (h3 : ∀ x, T (T (T x)) = x) :
    T (T (A.add (A.add (T z) f) (A.neg f))) = z ∧
      A.add (T (T (T (A.add z (A.neg f))))) f = z := by
  constructor
  · rw [A.assoc, A.cancel, A.rightZero, h3]
  · rw [h3, A.assoc, A.comm (A.neg f) f, A.cancel, A.rightZero]

#print axioms w_retained
#print axioms local_inverse
#print axioms w_return
#print axioms w_closed
end AffineInit
