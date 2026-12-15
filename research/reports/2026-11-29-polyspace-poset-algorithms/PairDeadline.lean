import Std

/-!
For a fixed core chain, number each free slot by the number of core
labels preceding it. Two different slots may have the same number.
Swapping the two residual tokens leaves the slot numbers unchanged.
-/

namespace PairDeadline

def before (i u : Nat) : Int := if i < u then 1 else 0

/-- Number of assignments of two distinct tokens with upper deadlines
    x and y to two fixed slots in that order or the reverse order. -/
def mixed (i j x y : Nat) : Int :=
  before i x * before j y + before j x * before i y

set_option maxHeartbeats 1600000 in
/-- Twice the count for an ordered residual pair on two slots equals
    the gated linear combination of deadline counts. Endpoints are
    (a,b) for the smaller token and (c,d) for the larger one. -/
theorem twoSlots (i j a b c d : Nat)
    (hij : i ≤ j) (hab : a ≤ b) (hcd : c ≤ d) (hac : a ≤ c) (hbd : b ≤ d) :
    2 * (if a ≤ i ∧ i < b ∧ c ≤ j ∧ j < d then (1 : Int) else 0) =
      2 * mixed i j b d - 2 * mixed i j a d + 2 * mixed i j a c -
        (if c < b then mixed i j b b + mixed i j c c else 2 * mixed i j b c) := by
  unfold mixed before
  repeat' first | rfl | (exfalso; omega) | split

#print axioms twoSlots
end PairDeadline
