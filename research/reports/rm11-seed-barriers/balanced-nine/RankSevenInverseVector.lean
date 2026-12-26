import Lean

namespace BalancedNine.InverseVector

abbrev Trit := Fin 3

def plusPlane (aP aN bP bN : Bool) : Bool :=
  (aP && !(bP || bN)) || (!(aP || aN) && bP) || (aN && bN)

def minusPlane (aP aN bP bN : Bool) : Bool :=
  (aN && !(bP || bN)) || (!(aP || aN) && bN) || (aP && bP)

def tritOf (p n : Bool) : Trit := if p then 1 else if n then 2 else 0

def pos (x : Trit) : Bool := x == 1

def neg (x : Trit) : Bool := x == 2

theorem one_hot_update : ∀ x y : Trit,
    plusPlane (pos x) (neg x) (pos y) (neg y) = pos (x + y) ∧
    minusPlane (pos x) (neg x) (pos y) (neg y) = neg (x + y) := by decide

def h4 (a b c d : Trit) : List Trit :=
  [a+b+c+d, a-b+c-d, a+b-c-d, a-b-c+d]

def active (a b c d : Trit) : Nat := [a,b,c,d].countP (fun x => x != 0)

def fourOdd (a b c d : Trit) : Bool :=
  ([a,b,c,d].countP neg) % 2 == 1

def physicalWeight (a b c d : Trit) : Nat :=
  (h4 a b c d).countP (fun x => x != 0)

theorem h4_support_size : ∀ a b c d : Trit,
    physicalWeight a b c d =
       if active a b c d == 1 then 4
       else if active a b c d == 4 then if fourOdd a b c d then 4 else 1
       else active a b c d := by decide

-- For nonzero channels, even swappings of signs preserve physical
-- cardinality.  This is the only parity quantity used at weight four.
theorem h4_support_size_from_counts (a b c d e f g h : Trit)
    (ha : active a b c d = active e f g h)
    (hp : fourOdd a b c d = fourOdd e f g h) :
    physicalWeight a b c d = physicalWeight e f g h := by
  rw [h4_support_size, h4_support_size, ha, hp]

#print axioms one_hot_update
#print axioms h4_support_size
#print axioms h4_support_size_from_counts

end BalancedNine.InverseVector
