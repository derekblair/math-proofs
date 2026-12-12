import WheelCore
set_option autoImplicit false

namespace EGWheel

theorem face_ge (x : Label) : 5 ≤ face x := by
  rcases everyLabel x with rfl | rfl | rfl | rfl <;> decide

theorem weight_ge (w : Word) (j : Nat) : 3 ≤ weight w j := by
  have h := face_ge (w.getD (j % w.length) 0)
  unfold weight
  omega

private theorem adjCountLe (m n : Nat) (xs : List Nat) :
    (xs.filter (fun i => m.testBit i && m.testBit ((i+1) % n))).length ≤
      (xs.filter fun i => m.testBit i).length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    cases h : m.testBit i <;> cases g : m.testBit ((i+1)%n) <;>
      simp [h,g] <;> omega

private theorem chooseWeight (w : Word) (m : Nat) (xs : List Nat) :
    3 * (xs.filter fun i => m.testBit i).length ≤
      ((xs.map fun i => if m.testBit i then weight w i else 0)).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have h := weight_ge w i
    cases a : m.testBit i <;> simp [a] <;> omega

theorem subtractionSafe (w : Word) (m : Nat) :
    2 * (((List.range w.length).filter
      fun i => m.testBit i && m.testBit ((i+1)%w.length))).length ≤
    w.length + ((List.range w.length).map
      (fun i => if m.testBit i then weight w i else 0)).sum := by
  have a := adjCountLe m w.length (List.range w.length)
  have b := chooseWeight w m (List.range w.length)
  omega

theorem centralLength_signed (w : Word) (m : Nat) :
    (centralLength w m : Int) =
      (w.length + ((List.range w.length).map
        (fun i => if m.testBit i then weight w i else 0)).sum : Nat) -
      (2 * (((List.range w.length).filter
        fun i => m.testBit i && m.testBit ((i+1)%w.length))).length : Nat) := by
  unfold centralLength
  exact Nat.cast_sub (subtractionSafe w m)

#print axioms centralLength_signed
end EGWheel
