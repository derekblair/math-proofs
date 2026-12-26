import WordRuns

namespace NfaHalfDegreeGap
open GlobalGapWords
variable {Q A : Type*} [Fintype Q] [DecidableEq Q]

/-- A genuine half-degree upper bound cannot coexist with a top-degree
lower bound on any complete, unbounded length residue. -/
theorem exact_branches_disjoint (δ : A → Matrix Q Q ℕ) (I F : Finset Q)
    {p H budget residue d : ℕ} (hp : 0<p)
    (high : ∀ w : List A, H≤w.length → w.length ≡ residue [MOD p] →
      0<score δ I F w → w.length^(d+1) ≤ score δ I F w * budget)
    (low : ∃ N : ℕ, ∃ B : ℝ, 0≤B ∧ ∀ n : ℕ, N≤n → n ≡ residue [MOD p] →
      ∃ v : List A, v.length=n ∧ 0<score δ I F v ∧
        (score δ I F v : ℝ) ≤ B*(n:ℝ)^d*Real.sqrt n) : False := by
  obtain ⟨N,B,hB,hw⟩ := low
  obtain ⟨m,hm⟩ := exists_nat_gt ((B*(budget:ℝ))^2)
  let k := max (max H N) m + 1
  let n := residue+k*p
  have hk : k≤n := by
    have h := Nat.mul_le_mul_left k (show 1≤p by omega)
    simp only [Nat.mul_one] at h
    exact h.trans (Nat.le_add_left (k*p) residue)
  have hkn : max (max H N) m < n := Nat.lt_of_succ_le hk
  have hH : H≤n := (le_max_left H N).trans ((le_max_left _ _).trans hkn.le)
  have hN : N≤n := (le_max_right H N).trans ((le_max_left _ _).trans hkn.le)
  have hmn : m<n := (le_max_right _ _).trans_lt hkn
  have hnpos : 0<n := Nat.zero_lt_of_lt hmn
  have hres : n ≡ residue [MOD p] := by simp [Nat.ModEq,n,Nat.add_mod]
  obtain ⟨v,hv,ha,hsmall⟩ := hw n hN hres
  have hlarge := high v (hv ▸ hH) (hv ▸ hres) ha
  rw [hv] at hlarge
  have hlow : (n:ℝ)^(d+1) ≤ (score δ I F v : ℝ)*(budget:ℝ) := by
    exact_mod_cast hlarge
  have hn' : (0:ℝ)<n := by exact_mod_cast hnpos
  have hs : 0<Real.sqrt n := Real.sqrt_pos.2 hn'
  have hs2 : (Real.sqrt n)^2=(n:ℝ) := Real.sq_sqrt hn'.le
  have hz : 0<(n:ℝ)^d * Real.sqrt n := by positivity
  have hproduct : ((n:ℝ)^d * Real.sqrt n)*Real.sqrt n ≤
      ((n:ℝ)^d * Real.sqrt n)*(B*(budget:ℝ)) := by
    calc
      _ = (n:ℝ)^d * (Real.sqrt n)^2 := by ring
      _ = (n:ℝ)^(d+1) := by rw [hs2,pow_succ]
      _ ≤ _ := hlow
      _ ≤ B*(n:ℝ)^d*Real.sqrt n*(budget:ℝ) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by ring
  have hle := le_of_mul_le_mul_left hproduct hz
  have hnm : (m:ℝ) < n := by exact_mod_cast hmn
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show
    0 ≤ B*(budget:ℝ)+Real.sqrt n by positivity)]

#print axioms exact_branches_disjoint
end NfaHalfDegreeGap
