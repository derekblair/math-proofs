import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset
namespace FranklTrimmedFiber

variable {V : Type*} [DecidableEq V]

/-- Removing a single row with every support point preserves each complement count. -/
theorem misses_erase {X : Finset (Finset V)} {T : Finset V} {z : V} (h : z ∈ T) :
    ((X.erase T).filter (fun A => z ∉ A)) = X.filter (fun A => z ∉ A) := by
  ext A
  simp only [mem_filter, mem_erase]
  constructor
  · exact fun hA => ⟨hA.1.2, hA.2⟩
  · rintro ⟨hA, hz⟩
    exact ⟨⟨fun hEq => hz (hEq.symm ▸ h), hA⟩, hz⟩

/-- The union of the double-avoiding family lies in the top of a single fibre
whenever union into that fibre preserves it. -/
theorem support_in_top {F X : Finset (Finset V)} {T : Finset V}
    (hX : X.Nonempty) (top : ∀ A ∈ X, A ⊆ T)
    (join : ∀ A ∈ F, ∀ B ∈ X, A ∪ B ∈ X) :
    ∀ A ∈ F, A ⊆ T := by
  obtain ⟨B,hB⟩ := hX
  intro A hA z hz
  exact top (A ∪ B) (join A hA B hB) (mem_union.mpr (Or.inl hz))

/-- Equalized table counts on the actual support imply the incidence cap,
given the cross-intersection double count and the coordinate deficit bound. -/
theorem equalized_incidence {S : Finset V} (r k : ℤ) (hr : 0 < r)
    (a b w budget : V → ℤ)
    (ab : ∀ z ∈ S, a z ≤ r ∧ b z ≤ r)
    (cell : ∀ z ∈ S, w z ≤ a z + b z - r + budget z)
    (cross : ∑ z ∈ S, a z * b z ≤ k*r*r) :
    ∑ z ∈ S, w z ≤ k*r + ∑ z ∈ S, budget z := by
  have hlocal (z) (hz : z ∈ S) : r * w z ≤ a z * b z + r * budget z := by
    obtain ⟨ha,hb⟩ := ab z hz
    have hgap := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    have hcell := mul_le_mul_of_nonneg_left (cell z hz) hr.le
    linarith only [show 0 ≤ r*r-r*b z-a z*r+a z*b z by
      convert hgap using 1 <;> ring, hcell]
  have htotal := sum_le_sum hlocal
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at htotal
  have hmul : r * (∑ z ∈ S, w z) ≤ r * (k*r+∑ z ∈ S, budget z) := by
    calc
      _ ≤ (∑ z ∈ S, a z * b z) + r * (∑ z ∈ S, budget z) := htotal
      _ ≤ k*r*r + r * (∑ z ∈ S, budget z) := add_le_add_left cross _
      _ = _ := by ring
  exact le_of_mul_le_mul_left hmul hr

theorem unequal_cells (t r f f00 c a b : ℤ)
    (frequencies : f = f00 + (r+1-a) + (r-b) + (r-2-c))
    (half : t=2*r-1) (charge : c-(t-f)≤1) :
    f00 ≤ a+b-r+1 := by omega

theorem one_extra_cells (t r f f00 c a b zB : ℤ)
    (frequencies : f = f00 + (r+1-a) + (r+1-b) + (r-c))
    (half : t=2*r+1) (charge : c-(t-f)≤1+zB) :
    f00 ≤ a+b-r+zB := by omega

theorem next_band_asymmetric (n r m W : ℤ) (hs : r=n+1)
    (hm : m≤n-2) (hf : W≤2*r+m) : W≤3*n := by omega

#print axioms misses_erase
#print axioms support_in_top
#print axioms equalized_incidence
#print axioms unequal_cells
#print axioms one_extra_cells
#print axioms next_band_asymmetric
end FranklTrimmedFiber
