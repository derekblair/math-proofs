import Mathlib

namespace QuinticFiveTesterParity
open Finset

/-- Summing the five tester-internal edge counts: contributions of weight
four vanish modulo two, while contributions of weight three survive. -/
theorem even_four_total (two four incidence : ℕ)
    (incidence_eq : incidence = 4*two + 3*four)
    (heven : Even incidence) : Even four := by
  obtain ⟨k,hk⟩ := heven
  refine ⟨four/2,?_⟩
  omega

/-- A seam edge is used by all four-crossing cycles except those whose
omitted crossing is this seam. This transfers its evenness to the local
compatible pairing count and the two neighboring path counts. -/
theorem matching_congruence (A rest ta tb : ℕ)
    (all_four_even : Even (A+rest))
    (seam_even : Even (rest+ta+tb)) :
    A % 2 = (ta+tb) % 2 := by
  obtain ⟨k,hk⟩ := all_four_even
  obtain ⟨l,hl⟩ := seam_even
  omega

theorem positive_even_two (A ta tb : ℕ)
    (h : A % 2 = (ta+tb) % 2) (he : Even ta) (hf : Even tb)
    (ha : 0 < A) : 2 ≤ A := by
  obtain ⟨k,hk⟩ := he
  obtain ⟨l,hl⟩ := hf
  omega

/-- The three individual nonoriented local pairing counts have the
same parity whenever each sum compatible with an exterior pairing is even. -/
theorem individual_parities (a b c : ℕ) (ab : Even (a+b)) (ac : Even (a+c))
    (bc : Even (b+c)) : a%2 = b%2 ∧ a%2 = c%2 := by
  obtain ⟨x,hx⟩ := ab
  obtain ⟨y,hy⟩ := ac
  obtain ⟨z,hz⟩ := bc
  omega

theorem packing_induction (n : ℕ) (count : ℕ → ℕ)
    (h0 : 1 ≤ count 0) (h : ∀ i < n, 2*count i ≤ count (i+1)) :
    2^n ≤ count n := by
  have step : ∀ i ≤ n, 2^i ≤ count i := by
    intro i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih =>
      intro hi
      rw [pow_succ, mul_comm]
      exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans (h i (by omega))
  exact step n le_rfl

#print axioms even_four_total
#print axioms matching_congruence
#print axioms positive_even_two
#print axioms individual_parities
#print axioms packing_induction

/-- Either pair of the exterior matching gives the same tester
congruence, a consequence also seen by closing all ports to one new vertex. -/
theorem tester_row_even (a b c d A : ℕ)
    (h₁ : A % 2 = (a+b) % 2) (h₂ : A % 2 = (c+d) % 2) :
    Even (a+b+c+d) := by
  refine ⟨(a+b+c+d)/2,?_⟩
  omega

#print axioms tester_row_even
end QuinticFiveTesterParity
