import Mathlib.Tactic

/-! Arithmetic for uniform-coordinate and homogeneous-chain interval certificates.
The conditional order-polytope argument and finite interval covering are written. -/
namespace GapPartitionCrossing

theorem middle (f : ℕ → ℚ) (n : ℕ) (first : f 0 ≤ 1/3)
    (last : 1/3 ≤ f n) (step : ∀ i, i < n → f (i+1) ≤ f i + 1/3) :
    ∃ i, i ≤ n ∧ 1/3 ≤ f i ∧ f i ≤ 2/3 := by
  induction n with
  | zero =>
    exact ⟨0, le_rfl, last, by linarith⟩
  | succ n ih =>
    by_cases h : f (n+1) ≤ 2/3
    · exact ⟨n+1, le_rfl, last, h⟩
    · have h' := step n (by omega)
      obtain ⟨i,hi,hlo,hhi⟩ := ih (by linarith) (fun j hj => step j (by omega))
      exact ⟨i, by omega, hlo, hhi⟩

theorem midpoint_crossing (f : ℕ → ℚ) (n : ℕ) (d : ℚ)
    (hd : 0≤d) (first : f 0 ≤ (1-d)/2) (last : (1-d)/2 ≤ f n)
    (step : ∀ i, i<n → f (i+1) ≤ f i + d) :
    ∃ i, i≤n ∧ (1-d)/2 ≤ f i ∧ f i ≤ (1+d)/2 := by
  induction n with
  | zero => exact ⟨0,le_rfl,last,by linarith⟩
  | succ n ih =>
    by_cases h : f (n+1) ≤ (1+d)/2
    · exact ⟨n+1, le_rfl, last, h⟩
    · have h' := step n (by omega)
      obtain ⟨i,hi,hlo,hhi⟩ := ih (by linarith) (fun j hj => step j (by omega))
      exact ⟨i,by omega,hlo,hhi⟩

theorem overlapping_chain_gap (s v u t δ ε η : ℚ) (hd : δ ≤ 1)
    (he : 0 ≤ ε) (heδ : ε ≤ δ) (hn : 0 ≤ η) (hnδ : η ≤ δ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : s ≤ v)
    (hs1 : s ≤ 1) (ht : t ≤ 1) :
    s + ε*(t-s) ≤ (1-η)*v + η*u + δ := by
  have h1 : ε*(t-s) ≤ δ*(1-s) := by
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right ht s) he).trans
      (mul_le_mul_of_nonneg_right heδ (by linarith))
  have h2 : (1-δ)*s ≤ (1-δ)*v :=
    mul_le_mul_of_nonneg_left hs (by linarith)
  have h3 : (1-δ)*v ≤ (1-η)*v := by
    exact mul_le_mul_of_nonneg_right (by linarith) hv
  have h4 : 0 ≤ η*u := mul_nonneg hn hu
  nlinarith

theorem uniform_covering_singleton (a b : ℚ) (ha : 0≤a) (ha' : a<1/3)
    (hb : 2/3<b) (hb' : b≤1) :
    1/3 < (a+b)/2 ∧ (a+b)/2 < 2/3 := by
  constructor <;> linarith

theorem uniform_covering_chain_brackets (a b d : ℚ)
    (ha : 0≤a) (ha' : a<1/3) (hb : 2/3<b) (hb' : b≤1)
    (_hd : 0≤d) (hd' : d≤1/3) :
    a+d*(b-a) < 2/3 ∧ 1/3 < b-d*(b-a) := by
  have h : d*(b-a) ≤ (b-a)/3 := by
    have h' : 0 ≤ b-a := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hd' h']
  constructor <;> linarith

#print axioms middle
#print axioms midpoint_crossing
#print axioms overlapping_chain_gap
#print axioms uniform_covering_singleton
#print axioms uniform_covering_chain_brackets
end GapPartitionCrossing
