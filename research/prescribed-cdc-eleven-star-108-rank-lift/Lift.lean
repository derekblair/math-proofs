import Std

namespace PendantLift

def dot (m x : Fin 4) : Bool :=
  (m.val.testBit 0 && x.val.testBit 0) !=
    (m.val.testBit 1 && x.val.testBit 1)

-- Any nonzero F2-linear functional accepts exactly two hues, and
-- from either accepted hue there is another accepted nonzero choice.
theorem alternate : ∀ m x : Fin 4, dot m x = true →
    ∃ y : Fin 4, y ≠ 0 ∧ y ≠ x ∧ dot m y = true := by decide

def edgeCut (h x y : Nat) : Nat :=
  if x != y then 1 else if x == 0 then 0 else min 2 h

def twigCut (t s : Nat) : Nat :=
  if t == 0 then 2*s else
  if t == 1 then 1 else
  if t == 2 then 1+s else
  2-s

def pinCost (t h x : Nat) : Nat :=
  min (edgeCut h x 0 + twigCut t 0) (edgeCut h x 1 + twigCut t 1)

theorem nonrare_terminal : ∀ h : Fin 3, ∀ x : Fin 2,
    pinCost 0 h.val x.val = x.val := by decide

theorem rare_terminal : ∀ t : Fin 3, ∀ h : Fin 3, ∀ x : Fin 2,
    pinCost t.val h.val x.val =
      pinCost t.val (min 1 h.val) x.val := by decide

theorem rare_major_positive_full : ∀ a x : Fin 4, a ≠ 0 →
    ∃ c : Fin 4, c ≠ 0 ∧ c ≠ a ∧ (x = 0 ∨ c ≠ x) := by decide

example : (pinCost 3 0 0, pinCost 3 0 1) = (2,1) := by decide
example : (pinCost 3 1 0, pinCost 3 1 1) = (2,2) := by decide
example : (pinCost 3 2 0, pinCost 3 2 1) = (2,3) := by decide

theorem literal_positive_nonzero : ∀ a x : Fin 4, a ≠ 0 → x ≠ 0 →
    ∃ c : Fin 4, c ≠ 0 ∧ c ≠ a ∧ c ≠ x := by decide

example : 2*(11 + 10 + 2 + 8*4)-2 = 108 := by decide
#print axioms alternate
#print axioms nonrare_terminal
#print axioms rare_terminal
#print axioms rare_major_positive_full
#print axioms literal_positive_nonzero
end PendantLift
