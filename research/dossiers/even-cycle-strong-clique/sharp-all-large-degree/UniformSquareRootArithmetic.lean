import LightPairSavings

namespace StrongCliqueWeighted

theorem square_root_large_deficit_saving (r l a d : ℕ)
    (hr : 160 ≤ r) (hl : r ≤ 20*l) (ha : a ≤ l) (hd : l-4 ≤ d) :
    l*(r/80) ≤ (l-a)*d+a.choose 2 := by
  let x := l-a
  have hL : 8 ≤ l := by omega
  have hx : x+a = l := by dsimp [x]; omega
  have hX : ((x : ℕ) : ℤ)+(a : ℤ) = (l : ℤ) := by exact_mod_cast hx
  have hch := int_two_choose_two a
  have hsq : 0 ≤ ((x : ℤ)-3)*((x : ℤ)-4) := by
    by_cases h : x ≤ 3
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have h₀ : 2*((r/80 : ℕ) : ℤ) ≤ (l : ℤ)-4 := by omega
  have h₁ : 0 ≤ (l : ℤ)*((l : ℤ)-4-2*((r/80 : ℕ) : ℤ)) :=
    mul_nonneg (by omega) (by omega)
  have h₂ : 24 ≤ 3*(l : ℤ) := by omega
  have h₃ : 0 ≤ (x : ℤ)*((d : ℤ)-((l : ℤ)-4)) :=
    mul_nonneg (by omega) (by omega)
  have ht : (l : ℤ)*((r/80 : ℕ) : ℤ) ≤ (x : ℤ)*(d : ℤ)+(a.choose 2 : ℤ) := by
    rw [show (a : ℤ) = (l : ℤ)-(x : ℤ) by omega] at hch
    nlinarith only [hch,hsq,h₁,h₂,h₃]
  exact_mod_cast ht

theorem square_root_small_geometry (K r l q h c : ℕ)
    (hr : 160 ≤ r) (hK : r*r ≤ K) (hl : 2 ≤ l) (hlt : 20*l < r)
    (hq : q+l = 2*K+1) (hh : h ≤ 5*l) (hc : c ≤ 17*l) :
    K+1 < q ∧
    4*(q/5)+l+2*h+1 ≤ q ∧
    c+4*c+l/2+10 ≤ q ∧
    3*c+4 ≤ q ∧ c+1+r/80 ≤ q ∧ h+1+r/80 ≤ q := by
  have hn := Nat.mul_le_mul_right r hr
  have hKr : 160*r ≤ K := hn.trans hK
  omega

theorem square_root_small_density (K r l q c : ℕ)
    (hr : 160 ≤ r) (hK : r*r ≤ K) (hlt : 20*l < r)
    (hq : q+l = 2*K+1) (hc : c ≤ 17*l) :
    2*(l*(r/80)) + 5*c*c + 8*c ≤ 2*q := by
  have hcl : 20*c ≤ 17*r := by omega
  have hProd := Nat.mul_le_mul hcl hcl
  have hlr : 1600*(l*(r/80)) ≤ r*r := by
    have h₁ : 20*l ≤ r := by omega
    have h₂ : 80*(r/80) ≤ r := by omega
    have h := Nat.mul_le_mul h₁ h₂
    calc
      1600*(l*(r/80)) = (20*l)*(80*(r/80)) := by ring
      _ ≤ r*r := h
  have hR := (Nat.mul_le_mul_right r hr).trans hK
  have hp : (20*(c : ℤ))*(20*(c : ℤ)) ≤ (17*(r : ℤ))*(17*(r : ℤ)) := by
    exact_mod_cast hProd
  have hL : 1600*((l : ℤ)*((r/80 : ℕ) : ℤ)) ≤ (r : ℤ)*(r : ℤ) := by
    exact_mod_cast hlr
  have hKZ : (r : ℤ)*(r : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
  have hRZ : 160*(r : ℤ) ≤ (K : ℤ) := by exact_mod_cast hR
  have hqZ : (q : ℤ)+(l : ℤ) = 2*(K : ℤ)+1 := by exact_mod_cast hq
  have hltZ : 20*(l : ℤ) ≤ (r : ℤ) := by omega
  have hcZ : 20*(c : ℤ) ≤ 17*(r : ℤ) := by exact_mod_cast hcl
  have hz : 2*((l : ℤ)*((r/80 : ℕ) : ℤ))+5*(c : ℤ)*(c : ℤ)+8*(c : ℤ) ≤ 2*(q : ℤ) := by
    nlinarith only [hp,hL,hKZ,hRZ,hqZ,hltZ,hcZ]
  exact_mod_cast hz

#print axioms square_root_large_deficit_saving
#print axioms square_root_small_geometry
#print axioms square_root_small_density
end StrongCliqueWeighted
