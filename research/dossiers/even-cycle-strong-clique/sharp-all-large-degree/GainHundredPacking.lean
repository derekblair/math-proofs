import Mathlib

namespace StrongCliqueWeighted

private theorem gainHundred_two_choose_two (v : ℕ) :
    2*(v.choose 2 : ℤ) = (v : ℤ)*((v : ℤ)-1) := by
  have h : 2*v.choose 2 = v*(v-1) := by
    rw [Nat.choose_two_right]
    have hE : v*(v-1)%2 = 0 := by
      have h0 := Nat.mul_mod v (v-1) 2
      by_cases hv : v%2 = 0
      · simpa [hv] using h0
      · have h1 : (v-1)%2 = 0 := by omega
        simpa [h1] using h0
    omega
  cases v with
  | zero => decide
  | succ v =>
    have h' := congrArg (fun x : ℕ ↦ (x : ℤ)) h
    push_cast [Nat.cast_sub (show 1 ≤ v+1 by omega)] at h'
    push_cast
    nlinarith only [h']

/-- The slot-padded light cost attains its lower envelope at deficiencies
one and two for d≥l−2, or loses at most six for d≥l−4. -/
theorem gain_hundred_packing_minima (l a d : ℕ) (ha : a ≤ l) (hl : 4 ≤ l) :
    (l-2 ≤ d → l.choose 2 ≤ (l-a)*d+a.choose 2+1) ∧
    (l-4 ≤ d → l.choose 2 ≤ (l-a)*d+a.choose 2+6) := by
  let x : ℤ := (l : ℤ)-(a : ℤ)
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hxc : ((l-a : ℕ) : ℤ) = x := Nat.cast_sub ha
  have hL := gainHundred_two_choose_two l
  have hA := gainHundred_two_choose_two a
  have hcast {K : ℕ} (hK : K ≤ l) :
      ((l-K : ℕ) : ℤ) = (l : ℤ)-(K : ℤ) := Nat.cast_sub hK
  constructor
  · intro hd
    have h : 0 ≤ (x-1)*(x-2) := by
      by_cases hs : x ≤ 1
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have ht : (l.choose 2 : ℤ) ≤ x*((l : ℤ)-2)+(a.choose 2 : ℤ)+1 := by
      dsimp [x] at h ⊢
      nlinarith only [h,hL,hA]
    rw [← hxc,← show ((l-2 : ℕ) : ℤ) = (l : ℤ)-2 by exact hcast (by omega : 2 ≤ l)] at ht
    have htn : l.choose 2 ≤ (l-a)*(l-2)+a.choose 2+1 := by exact_mod_cast ht
    exact htn.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _) _)
  · intro hd
    have h : 0 ≤ (x-3)*(x-4) := by
      by_cases hs : x ≤ 3
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have ht : (l.choose 2 : ℤ) ≤ x*((l : ℤ)-4)+(a.choose 2 : ℤ)+6 := by
      dsimp [x] at h ⊢
      nlinarith only [h,hL,hA]
    rw [← hxc,← show ((l-4 : ℕ) : ℤ) = (l : ℤ)-4 by exact hcast hl] at ht
    have htn : l.choose 2 ≤ (l-a)*(l-4)+a.choose 2+6 := by exact_mod_cast ht
    exact htn.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _) _)

/-- Sharper light packing supplies an entire one-percent gain at the
large-deficit threshold, including the zero and one root cases. -/
theorem gain_hundred_large_deficit (K l q a d : ℕ)
    (hK : 200 ≤ K) (hq : q+l = 2*K+1) (hl : 2*(K/100)+2 ≤ l)
    (ha : a ≤ l) (hd : l-4 ≤ d) (hd' : 2 ≤ q → l-2 ≤ d) :
    l*(K/100) ≤ (l-a)*d+a.choose 2 := by
  have hx : 4 ≤ l := by omega
  obtain ⟨h2,h4⟩ := gain_hundred_packing_minima l a d ha hx
  have he := gainHundred_two_choose_two l
  have ht : (2 : ℤ)*(K/100 : ℕ)+1 ≤ (l : ℤ)-1 := by omega
  have hmul := mul_le_mul_of_nonneg_left ht (show (0 : ℤ) ≤ (l : ℤ) by positivity)
  by_cases hq' : 2 ≤ q
  · have hh := h2 (hd' hq')
    have hu : (l : ℤ)*(K/100 : ℕ)+1 ≤ (l.choose 2 : ℤ) := by
      have hsz : (2 : ℤ) ≤ (l : ℤ) := by omega
      nlinarith only [hmul,he,hsz]
    have hv : l*(K/100)+1 ≤ l.choose 2 := by exact_mod_cast hu
    omega
  · have hh := h4 hd
    have hu : (l : ℤ)*(K/100 : ℕ)+6 ≤ (l.choose 2 : ℤ) := by
      have hsz : (12 : ℤ) ≤ (l : ℤ) := by omega
      nlinarith only [hmul,he,hsz]
    have hv : l*(K/100)+6 ≤ l.choose 2 := by exact_mod_cast hu
    omega

#print axioms gain_hundred_packing_minima
#print axioms gain_hundred_large_deficit
end StrongCliqueWeighted
