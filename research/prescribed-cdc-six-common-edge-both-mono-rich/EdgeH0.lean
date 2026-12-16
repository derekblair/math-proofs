import Std

namespace EdgeH0

abbrev Word := BitVec 4
local instance : Std.Associative (fun x y : Bool => xor x y) := ⟨Bool.xor_assoc⟩
local instance : Std.Commutative (fun x y : Bool => xor x y) := ⟨Bool.xor_comm⟩

def odd (w : Word) : Bool :=
  xor (xor (w.getLsbD 0) (w.getLsbD 1)) (xor (w.getLsbD 2) (w.getLsbD 3))

theorem odd_xor (x y : Word) : odd (x ^^^ y) = xor (odd x) (odd y) := by
  simp only [odd, BitVec.getLsbD_xor]
  ac_rfl

theorem xor_cancel (s t : Word) : t ^^^ (s ^^^ t) = s := by
  calc
    _ = s ^^^ (t ^^^ t) := by ac_rfl
    _ = _ := by simp

/-- Opposite private H bits in the same-leaf-color mode. The low
word s comes from the private-one ordinary row; t is the private-zero
row before applying its tau-diagonal. -/
theorem same_opposite_bits (s t : Word) (hs : odd s = false) (ht : odd t = true) :
    ∃ p q : Word, odd p = true ∧ odd q = true ∧ p = q ∧ s = t ^^^ q := by
  have h : odd (s ^^^ t) = true := by rw [odd_xor,hs,ht]; decide
  exact ⟨s ^^^ t, s ^^^ t, h, h, rfl, (xor_cancel _ _).symm⟩

/-- Two private-one H rows in the different-mono-color mode.
Use an ordinary first row and shear an already diagonal second row. -/
theorem different_ones (s t : Word) (hs : odd s = false) (ht : odd t = false) :
    ∃ p q : Word, odd p = false ∧ odd q = false ∧ p = t ∧ s = t ^^^ q := by
  have h : odd (s ^^^ t) = false := by rw [odd_xor,hs,ht]; decide
  exact ⟨t, s ^^^ t, ht, h, rfl, (xor_cancel _ _).symm⟩

/-- A private-one V row can choose its low word to match any H
anchor after the H arm takes its permitted same-color direction. -/
theorem vertical_against_horizontal (p t : Word) (hp : odd p = true) :
    ∃ w : Word, odd w = false ∧
      (odd t = false → w = t) ∧ (odd t = true → w = t ^^^ p) := by
  cases h : odd t with
  | false => exact ⟨t,h,fun _ => rfl,fun j => by contradiction⟩
  | true =>
    have z : odd (t ^^^ p) = false := by rw [odd_xor,h,hp]; decide
    exact ⟨t ^^^ p,z,fun j => by contradiction,fun _ => rfl⟩

/-- Both private-zero H rows must use diagonal directions in the
same-color mode. A match therefore forces identical common anchors. -/
theorem same_zeros (s t p q : Word) (h : p = q) :
    s ^^^ p = t ^^^ q ↔ s = t := by
  subst q
  constructor
  · intro j
    have j' := congrArg (fun x => x ^^^ p) j
    simpa [BitVec.xor_assoc] using j'
  · intro j
    rw [j]

end EdgeH0

#print axioms EdgeH0.same_opposite_bits
#print axioms EdgeH0.different_ones
#print axioms EdgeH0.same_zeros

#print axioms EdgeH0.vertical_against_horizontal
