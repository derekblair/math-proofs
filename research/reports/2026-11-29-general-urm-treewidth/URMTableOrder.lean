import URMRecurrence

namespace URMChoice.Postorder
variable {K R : Type}

/-- The Strahler number counts slots in addition to the result slot.
An empty table still occupies a slot. -/
def rank : Plan K R → ℕ
  | .leaf _ => 0
  | .unary _ t => rank t
  | .join _ l r =>
    if rank l = rank r then rank l + 1 else max (rank l) (rank r)

def leaves : Plan K R → ℕ
  | .leaf _ => 1
  | .unary _ t => leaves t
  | .join _ l r => leaves l + leaves r

/-- Both depth-first orders are allowed. The first child's result
occupies one whole slot throughout evaluation of the second. -/
def Fits : Plan K R → ℕ → Prop
  | .leaf _, n => 0 < n
  | .unary _ t, n => Fits t n
  | .join _ l r, n =>
    (Fits l n ∧ Fits r (n-1)) ∨ (Fits r n ∧ Fits l (n-1))

theorem fits_iff (t : Plan K R) (n : ℕ) : Fits t n ↔ rank t < n := by
  induction t generalizing n with
  | leaf => rfl
  | unary g t ih => exact ih n
  | join g l r hl hr =>
    simp only [Fits, hl, hr, rank]
    split <;> omega

theorem rank_leaves (t : Plan K R) : 2 ^ rank t ≤ leaves t := by
  induction t with
  | leaf => exact le_rfl
  | unary g t ih => exact ih
  | join g l r hl hr =>
    rw [rank,leaves]
    split
    next eq => rw [pow_succ,eq]; rw [eq] at hl; omega
    next =>
      rcases le_total (rank l) (rank r) with h|h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega

theorem rank_log (t : Plan K R) : rank t ≤ Nat.log 2 (leaves t) :=
  Nat.le_log_of_pow_le (by decide) (rank_leaves t)

inductive Op (K R : Type) where
  | start (xs : Rows K R)
  | one (g : K → Rows K R)
  | two (rightFirst : Bool) (g : K → K → Rows K R)

/-- Evaluation order changes the locations of the arguments, never
their logical roles or the order of the two nested binds. -/
def script : Plan K R → List (Op K R)
  | .leaf xs => [.start xs]
  | .unary g t => script t ++ [.one g]
  | .join g l r =>
    if rank r ≤ rank l then script l ++ script r ++ [.two false g]
    else script r ++ script l ++ [.two true g]

abbrev Stack (K R : Type) := List (Rows K R)

variable [CommRing R] [DecidableEq K]

def fire : Op K R → Stack K R → Option (Rows K R)
  | .start xs, [] => some xs
  | .one g, [x] => some (bindRows x g)
  | .two false g, [y,x] | .two true g, [x,y] =>
    some (bindRows x fun k => bindRows y (g k))
  | _, _ => none

/-- The local test is made on the raw input to every collection.
The cap applies to all stack boundaries, including the final one. -/
inductive Run (test : Rows K R → Prop) (cap : ℕ) :
    List (Op K R) → Stack K R → Stack K R → Prop where
  | halt {s : Stack K R} (room : s.length ≤ cap) : Run test cap [] s s
  | step {op args tail xs ops out}
      (reduce : fire op args = some xs) (check : test xs)
      (room : (args ++ tail).length ≤ cap)
      (next : Run test cap ops (collect xs :: tail) out) :
      Run test cap (op :: ops) (args ++ tail) out

variable {test : Rows K R → Prop} {cap : ℕ}

theorem Run.append {p q : List (Op K R)} {s t u : Stack K R}
    (a : Run test cap p s t) (b : Run test cap q t u) :
    Run test cap (p ++ q) s u := by
  induction a with
  | halt => exact b
  | step reduce chk room _ ih => exact .step reduce chk room (ih b)

end URMChoice.Postorder

#print axioms URMChoice.Postorder.fits_iff
#print axioms URMChoice.Postorder.rank_leaves
#print axioms URMChoice.Postorder.rank_log
#print axioms URMChoice.Postorder.script
#print axioms URMChoice.Postorder.fire
#print axioms URMChoice.Postorder.Run.append
