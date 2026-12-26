import Std.Tactic

namespace NearUniformKey

theorem common_offset_separates (c r a b i j : Int)
    (hr : 0 ≤ r) (hc : r < c)
    (ha : 0 ≤ a ∧ a ≤ r) (hb : 0 ≤ b ∧ b ≤ r)
    (h : c*i + a = c*j + b) : i=j ∧ a=b := by
  have aux : ∀ u v : Int, u < v → c ≤ c*v - c*u := by
    intro u v huv
    have hp : c*1 ≤ c*(v-u) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_one, Int.mul_sub] at hp
    exact hp
  have hij : i=j := by
    rcases (show i<j ∨ i=j ∨ j<i by omega) with lt | eq | gt
    · have hh := aux i j lt
      omega
    · exact eq
    · have hh := aux j i gt
      omega
  constructor
  · exact hij
  · simpa [hij] using h

theorem uniform_error (d l c w a r z : Int)
    (hb : 0 ≤ a+z) (hr : a+z ≤ z+z)
    (hw : 0 ≤ w ∧ w ≤ r) (hl : 0 ≤ l)
    (hu : d * (l*r + z) ≤ l*c)
    (hd : 0 ≤ d) :
    -(l*c) ≤ d * (l*(c+w) + a - l*c) ∧
      d * (l*(c+w) + a - l*c) ≤ l*c := by
  have w' := Int.mul_le_mul_of_nonneg_left hw.2 hl
  have m : l*(c+w) + a - l*c ≤ l*r + z := by
    rw [Int.mul_add]
    omega
  constructor
  · have nonneg := Int.mul_nonneg hl hw.1
    have low : -(l*r + z) ≤ l*(c+w) + a - l*c := by
      have lr := Int.mul_nonneg hl (by omega : 0 ≤ r)
      rw [Int.mul_add]
      omega
    have mul := Int.mul_le_mul_of_nonneg_left low hd
    rw [Int.mul_neg] at mul
    omega
  · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left m hd) hu

#print axioms common_offset_separates
#print axioms uniform_error
end NearUniformKey
