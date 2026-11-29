import Mathlib

open scoped BigOperators

namespace SelectableFlowMoments

theorem radix_two {B a b c d : ℕ} (hb : b < B) (hd : d < B)
    (h : B*a+b = B*c+d) : a = c ∧ b = d := by
  have hm := congrArg (fun n : ℕ => n % B) h
  have hbd : b = d := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] using hm
  have hB : 0 < B := Nat.zero_lt_of_lt hb
  constructor
  · rw [hbd] at h
    exact Nat.eq_of_mul_eq_mul_left hB (Nat.add_right_cancel h)
  · exact hbd

theorem radix_three {B C a b c d e f : ℕ}
    (hb : b < B) (he : e < B) (hc : c < C) (hf : f < C)
    (h : C*(B*a+b)+c = C*(B*d+e)+f) : a=d ∧ b=e ∧ c=f := by
  obtain ⟨hhi, hlo⟩ := radix_two hc hf h
  obtain ⟨ha, hbe⟩ := radix_two hb he hhi
  exact ⟨ha, hbe, hlo⟩

theorem variance_zero {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : ℕ)
    (h1 : (∑ i, w i) = Fintype.card ι * x)
    (h2 : (∑ i, (w i)^2) = Fintype.card ι * x^2) : ∀ i, w i = x := by
  have hz1 : (∑ i, (w i : ℤ)) = (Fintype.card ι : ℤ) * x := by exact_mod_cast h1
  have hz2 : (∑ i, (w i : ℤ)^2) = (Fintype.card ι : ℤ) * (x : ℤ)^2 := by exact_mod_cast h2
  have hs : (∑ i, ((w i : ℤ) - x)^2) = 0 := by
    calc
      _ = (∑ i, (w i : ℤ)^2) - (∑ i, 2 * (x : ℤ) * (w i : ℤ)) +
          ∑ _i : ι, (x : ℤ)^2 := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 0 := by
        rw [← Finset.mul_sum, hz1, hz2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  intro i
  have hle : ((w i : ℤ) - x)^2 ≤ ∑ j, ((w j : ℤ) - x)^2 :=
    Finset.single_le_sum (f := fun j => ((w j : ℤ) - x)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hs] at hle
  have he : ((w i : ℤ) - x)^2 = 0 := le_antisymm hle (sq_nonneg _)
  have hdiff : (w i : ℤ) - x = 0 := by
    rw [pow_two, mul_eq_zero] at he
    exact he.elim id id
  exact_mod_cast sub_eq_zero.mp hdiff

theorem encoded_moments_constant {ι : Type*} [Fintype ι]
    (w : ι → ℕ) {x N B : ℕ} (hw : ∀ i, w i ≤ N) (hx : x ≤ N)
    (hB : Fintype.card ι * N^2 < B)
    (h : (∑ i, (B * w i + (w i)^2)) = Fintype.card ι * (B*x+x^2)) :
    ∀ i, w i = x := by
  have hlo : (∑ i, (w i)^2) < B := by
    refine lt_of_le_of_lt ?_ hB
    calc
      _ ≤ ∑ _i : ι, N^2 := Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (hw i) _)
      _ = _ := by simp
  have hrlo : Fintype.card ι * x^2 < B :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)) hB
  have hh :
      B*(∑ i, w i)+(∑ i, (w i)^2) = B*(Fintype.card ι*x)+ Fintype.card ι*x^2 := by
    convert h using 1
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    · ring
  obtain ⟨h1,h2⟩ := radix_two hlo hrlo hh
  exact variance_zero w x h1 h2

#print axioms radix_two
#print axioms radix_three
#print axioms encoded_moments_constant

end SelectableFlowMoments
