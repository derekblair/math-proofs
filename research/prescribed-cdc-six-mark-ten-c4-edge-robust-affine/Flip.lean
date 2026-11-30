import Std
namespace AffineShaft

def xorHue (x y : Fin 4) : Fin 4 :=
  ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩

def dot (p q : Fin 4) : Bool :=
  (p.val.testBit 0 && q.val.testBit 0) !=
    (p.val.testBit 1 && q.val.testBit 1)

theorem nonorthogonal_unforbidden : ∀ d banned : Fin 4,
    d ≠ 0 → ∃ v : Fin 4, v ≠ 0 ∧ v ≠ banned ∧ dot d v = true := by decide

theorem two_others_sum_to_anchor : ∀ x y v : Fin 4,
    x ≠ 0 → y ≠ 0 → v ≠ 0 → x ≠ y → x ≠ v → y ≠ v →
    xorHue x y = v := by decide

theorem scalar_change : ∀ a b v : Fin 4,
    dot (xorHue a b) v = (dot a v != dot b v) := by decide

example : 3*5*7*9*11*13*15 = 2027025 := by decide
example : 2 * 2^9 = 2^10 := by decide
#print axioms nonorthogonal_unforbidden
#print axioms two_others_sum_to_anchor
#print axioms scalar_change
end AffineShaft
namespace AffineAtlas

theorem binary_failure_constraint : ∀ a b : Bool,
    (a ≠ b) ↔ (a != b) = true := by decide

example : 31 + 9 + 4 + 15 + 9 + 9 = 77 := by decide
example : 326 + 32 = 358 := by decide
example : 6^6 = 46656 := by decide

end AffineAtlas
