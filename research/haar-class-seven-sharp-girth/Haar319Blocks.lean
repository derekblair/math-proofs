import Haar319RowPilot

namespace Haar319Row

/-- Block proofs may be produced separately, but must all use the same owner
functions. Otherwise the inverse need not establish cross-block injectivity. -/
theorem check_from_blocks (shift whereAt : Nat → Nat) (width n : Nat)
    (hw : 0 < width) (cov : M ≤ width * n)
    (hc : ∀ b < n, check shift whereAt (List.range' (width*b) width) = true) :
    check shift whereAt (List.range M) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' : i < width * n := Nat.lt_of_lt_of_le (List.mem_range.mp hi) cov
  have hb : i / width < n := (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [Nat.mul_comm] using hi')
  have hrest := Nat.mod_lt i hw
  have he := Nat.div_add_mod i width
  have hin : i ∈ List.range' (width*(i/width)) width := by
    apply List.mem_range'.mpr
    refine ⟨i%width,hrest,?_⟩
    simpa [Nat.mul_comm] using he.symm
  exact List.all_eq_true.mp (hc _ hb) i hin

#print axioms check_from_blocks
end Haar319Row
