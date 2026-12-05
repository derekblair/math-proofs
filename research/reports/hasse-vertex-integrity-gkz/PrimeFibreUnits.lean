import Mathlib

open scoped BigOperators
namespace PrimeFibreUnits

/-- A nonnegative fibre below p in every row has all its factorial
denominators prime-to-p, whenever every column has a positive entry. -/
theorem unit_factorial {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : ι → κ → ℕ) (u : κ → ℕ) (b : ι → ℕ)
    {p : ℕ} [Fact p.Prime]
    (hb : ∀ i, b i < p) (fib : ∀ i, (∑ j, A i j * u j)=b i)
    (pos : ∀ j, ∃ i, 1 ≤ A i j) (j : κ) :
    ((Nat.factorial (u j) : ℕ) : ZMod p) ≠ 0 := by
  obtain ⟨i,hi⟩ := pos j
  have hl : u j ≤ A i j * u j := by
    simpa using Nat.mul_le_mul_right (u j) hi
  have hr : A i j * u j ≤ ∑ t, A i t * u t :=
    Finset.single_le_sum (fun a _ => Nat.zero_le (A i a * u a)) (Finset.mem_univ j)
  have hu : u j < p := by rw [fib] at hr; exact lt_of_le_of_lt (hl.trans hr) (hb i)
  intro hz
  have hd : p ∣ Nat.factorial (u j) := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have pp : p.Prime := Fact.out
  exact (not_le_of_gt hu) (pp.dvd_factorial.mp hd)

#print axioms unit_factorial
end PrimeFibreUnits
