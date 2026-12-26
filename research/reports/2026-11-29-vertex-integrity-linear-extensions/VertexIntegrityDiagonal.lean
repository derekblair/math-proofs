import Mathlib

namespace VertexIntegrityDiagonal

def encode (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => a + B * encode B as

theorem encode_inj {B : ℕ} (hB : 0 < B) {as bs : List ℕ}
    (ha : ∀ x ∈ as, x < B) (hb : ∀ x ∈ bs, x < B)
    (hlen : as.length = bs.length) (h : encode B as = encode B bs) : as = bs := by
  induction as generalizing bs with
  | nil => exact List.eq_nil_of_length_eq_zero hlen.symm |>.symm
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hab := congrArg (fun x => x % B) h
      simp [encode, Nat.add_mod, Nat.mod_eq_of_lt (ha a (by simp)),
        Nat.mod_eq_of_lt (hb b (by simp))] at hab
      subst b
      have htail : encode B as = encode B bs := by
        simp only [encode, Nat.add_left_cancel_iff] at h
        exact Nat.eq_of_mul_eq_mul_left hB h
      congr 1
      exact ih (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx]))
        (by simpa using hlen) htail

theorem encode_ofFn_inj {B n : ℕ} (hB : 0 < B) {a b : Fin n → ℕ}
    (ha : ∀ i, a i < B) (hb : ∀ i, b i < B)
    (h : encode B (List.ofFn a) = encode B (List.ofFn b)) : a = b := by
  have hh : List.ofFn a = List.ofFn b := by
    apply encode_inj hB _ _ (by simp) h
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact ha i
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact hb i
  exact List.ofFn_injective hh

#print axioms encode_inj
#print axioms encode_ofFn_inj

/-- A finite set of admitted exponents produces no cross-talk after
encoding, including zero coefficients and the constant term. -/
theorem encoded_coeff {B n : ℕ} (hB : 0 < B)
    (S : Finset (Fin n → ℕ)) (digits : ∀ a ∈ S, ∀ i, a i < B)
    (coeff : (Fin n → ℕ) → ℚ) {a : Fin n → ℕ} (ha : a ∈ S) :
    (∑ b ∈ S, Polynomial.monomial (encode B (List.ofFn b)) (coeff b)).coeff
      (encode B (List.ofFn a)) = coeff a := by
  classical
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hne
    apply Polynomial.coeff_monomial_of_ne
    intro he
    exact hne (encode_ofFn_inj hB (digits b hb) (digits a ha) he.symm)
  · exact fun h => (h ha).elim

/-- Padding all exponent vectors by a common shift is injective, even
when translated from integer indices. -/
theorem translated_encode_inj {B n : ℕ} (hB : 0 < B)
    (shift x y : Fin n → ℤ)
    (hx : ∀ i, 0 ≤ x i + shift i) (hy : ∀ i, 0 ≤ y i + shift i)
    (hxb : ∀ i, (x i + shift i).toNat < B)
    (hyb : ∀ i, (y i + shift i).toNat < B)
    (h : encode B (List.ofFn (fun i => (x i + shift i).toNat)) =
      encode B (List.ofFn (fun i => (y i + shift i).toNat))) : x = y := by
  have hh := encode_ofFn_inj hB hxb hyb h
  funext i
  have h_i := congrFun hh i
  have hxi := hx i
  have hyi := hy i
  omega

#print axioms encoded_coeff
#print axioms translated_encode_inj

/-- For each coordinate, reversal inside the degree cap and then
selection of the stretched diagonal admit exactly the intended kernel index. -/
theorem reversed_diagonal_iff {n D j : ℕ} (m q : Fin n → ℕ)
    (hm : ∀ i, m i ≤ D * (j+1)) :
    (∀ i, (D*(j+1) - m i) + q i = D*(j+1)) ↔ q = m := by
  constructor
  · intro h
    funext i
    have ha := h i
    have hb := hm i
    omega
  · rintro rfl i
    exact Nat.sub_add_cancel (hm i)

theorem affine_decimation_injective (B d : ℕ) (hB : 0 < B) :
    Function.Injective (fun j : ℕ => d + B*j) := by
  intro j k h
  exact Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)

#print axioms reversed_diagonal_iff
#print axioms affine_decimation_injective
end VertexIntegrityDiagonal
