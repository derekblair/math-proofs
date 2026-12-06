import Lean

namespace ZeroMassEmptyRadicalPair

def twist (h : Bool) : Int := if h then -1 else 1

theorem incompatible (h : Bool) (s t : Int) (hs : s = 1 ∨ s = -1)
    (radical : t = twist h * s) (emptyPair : t = twist (!h) * s) : False := by
  rcases hs with hs | hs <;> cases h <;> simp_all [twist]

theorem sum_nonnegative (xs : List Int) (hs : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ xs.sum := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have ha := hs a (by simp)
    have hb := ih (by intro x hx; exact hs x (by simp [hx]))
    simp only [List.sum_cons]
    omega

theorem pointwise_zero (xs : List Int) (hs : ∀ x ∈ xs, 0 ≤ x)
    (hz : xs.sum = 0) (x : Int) (hx : x ∈ xs) : x = 0 := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    have ha := hs a (by simp)
    have hp : ∀ z ∈ xs, 0 ≤ z := by
      intro z h
      exact hs z (by simp [h])
    have hb := sum_nonnegative xs hp
    rw [List.sum_cons] at hz
    have ha0 : a = 0 := by omega
    have hb0 : xs.sum = 0 := by omega
    rcases List.mem_cons.mp hx with h | h
    · omega
    · exact ih hp hb0 h

def char5 (x y : Nat) : Int :=
  let n := x &&& y
  let odd := (List.range 5).foldl (fun h b => xor h (n.testBit b)) false
  if odd then -1 else 1

def F : List Int :=
  [1, 0, 1, 0, 1, 1, 0, -1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, -1, 1, 0, -1, 0, 0, 1, 0]

def correctionSites : List Nat := [2,4,5,7,10,14,18,22,24,25,27,30]

def D (y : Nat) : Int :=
  4 * ((List.range 32).map (fun x => F[x]! * char5 x y)).sum -
  3 * (correctionSites.map (fun x => F[x]! * char5 x y)).sum

def phaseAffineCheck : Bool :=
  (List.range 32).all fun y =>
    ([6,-2,-10,-18] : List Int).contains
      (twist (xor true (xor (y.testBit 3) (y.testBit 4))) * D y)

set_option maxHeartbeats 1200000 in
theorem lonePositiveAffine : phaseAffineCheck = true := by decide

end ZeroMassEmptyRadicalPair

#print axioms ZeroMassEmptyRadicalPair.incompatible
#print axioms ZeroMassEmptyRadicalPair.pointwise_zero
#print axioms ZeroMassEmptyRadicalPair.lonePositiveAffine
