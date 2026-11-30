import BinomialOneSided

namespace BinomialAngularKL
open Real
open scoped BigOperators

noncomputable def completeTailMoment (n : ℕ) (p x : ℝ) (tails : ℕ → Prop) : ℝ := by
  classical
  exact ∑ k ∈ Finset.range (n+1), if tails k then tiltedTerm n p x k else binMass p k (n-k)

theorem lowerMoment_as_tail (n : ℕ) (p x : ℝ) :
    lowerMoment n p x = completeTailMoment n p x (fun k : ℕ => (k:ℝ)<p*n) := by
  classical
  have h :
      Finset.range (n+1) \ lowerIndices n p =
        (Finset.range (n+1)).filter (fun k : ℕ => ¬ (k:ℝ)<p*n) := by
    ext k
    simp only [Finset.mem_sdiff,lowerIndices,Finset.mem_filter]
    tauto
  unfold lowerMoment completeTailMoment
  rw [h,lowerIndices,Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : (k:ℝ)<p*n <;> simp [hk]

theorem binMass_reflect (p : ℝ) (k l : ℕ) :
    binMass (1-p) l k = binMass p k l := by
  unfold binMass
  rw [Nat.add_comm l k,← Nat.choose_symm_add (a:=k) (b:=l),show 1-(1-p)=p by ring]
  ring

theorem bernKL_reflect (p q : ℝ) :
    bernKL (1-q) (1-p) = bernKL q p := by
  unfold bernKL
  rw [show 1-(1-q)=q by ring,show 1-(1-p)=p by ring]
  ring

theorem tiltedTerm_reflect {n k : ℕ} (hn : 0<n) (hk : k≤n) (p x : ℝ) :
    tiltedTerm n (1-p) x (n-k) = tiltedTerm n p x k := by
  have hnn : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hc : ((n-k:ℕ):ℝ)/n = 1-(k:ℝ)/n := by
    rw [Nat.cast_sub hk]
    field_simp [hnn]
  unfold tiltedTerm
  rw [show n-(n-k)=k by omega,binMass_reflect,hc,bernKL_reflect]

theorem upperMoment_reflection {n : ℕ} (hn : 0<n) (p x : ℝ) :
    completeTailMoment n p x (fun k : ℕ => p*n < (k:ℝ)) =
      lowerMoment n (1-p) x := by
  classical
  rw [lowerMoment_as_tail]
  unfold completeTailMoment
  let f := fun k : ℕ => if (k:ℝ)<(1-p)*n then tiltedTerm n (1-p) x k else binMass (1-p) k (n-k)
  change (∑ k ∈ Finset.range (n+1), (if p*n<(k:ℝ) then tiltedTerm n p x k else binMass p k (n-k))) =
    ∑ k ∈ Finset.range (n+1), f k
  calc
    _ = ∑ k ∈ Finset.range (n+1), f (n-k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k≤n := by have := Finset.mem_range.mp hk; omega
      have hp : (((n-k:ℕ):ℝ)<(1-p)*n) ↔ p*n<(k:ℝ) := by
        rw [Nat.cast_sub hkn]
        constructor <;> intro h <;> linarith
      dsimp [f]
      by_cases h : p*n<(k:ℝ)
      · rw [ite_eq_left h,ite_eq_left (hp.mpr h),tiltedTerm_reflect hn hkn p x]
      · rw [ite_eq_right h,ite_eq_right (fun h' => h (hp.mp h')),show n-(n-k)=k by omega,binMass_reflect]
    _ = _ := by simpa using Finset.sum_range_reflect f (n+1)

theorem agrawal_upper_near_one {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx0 : 168/169≤x) (hx : x<1) :
    completeTailMoment n p x (fun k : ℕ => p*n<(k:ℝ)) ≤ 1/√(1-x) := by
  rw [upperMoment_reflection hn]
  exact agrawal_lower_near_one hn (by linarith) (by linarith) hx0 hx

theorem lowerMoment_zero (n : ℕ) (x : ℝ) : lowerMoment n 0 x = 1 := by
  rw [lowerMoment_as_tail, ← binomial_normalized n 0]
  unfold completeTailMoment
  apply Finset.sum_congr rfl
  intro k _
  have h : ¬ (k:ℝ)<0 := not_lt_of_ge (by positivity)
  simp [h]

theorem lowerMoment_one (n : ℕ) (x : ℝ) : lowerMoment n 1 x = 1 := by
  calc
    lowerMoment n 1 x = ∑ k ∈ Finset.range (n+1), binMass 1 k (n-k) := by
      rw [lowerMoment_as_tail]
      unfold completeTailMoment
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : (k:ℝ)<1*n
      · rw [ite_eq_left h]
        have hl : k<n := by simp only [one_mul] at h; exact_mod_cast h
        have hsub : n-k ≠ 0 := by omega
        simp [tiltedTerm,binMass,zero_pow hsub]
      · rw [ite_eq_right h]
    _ = 1 := binomial_normalized n 1

theorem agrawal_lower_near_one_closed {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0≤p) (hp1 : p≤1) (hx0 : 168/169≤x) (hx : x<1) :
    lowerMoment n p x ≤ 1/√(1-x) := by
  have hunit : (1:ℝ) ≤ 1/√(1-x) := by
    apply (le_div_iff₀ (sqrt_pos.2 (sub_pos.mpr hx))).2
    rw [one_mul]
    exact (sqrt_le_left (by norm_num : (0:ℝ)≤1)).2 (by linarith)
  rcases eq_or_lt_of_le hp with rfl | hp
  · rwa [lowerMoment_zero]
  rcases eq_or_lt_of_le hp1 with rfl | hp1
  · rwa [lowerMoment_one]
  exact agrawal_lower_near_one hn hp hp1 hx0 hx

theorem agrawal_upper_near_one_closed {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0≤p) (hp1 : p≤1) (hx0 : 168/169≤x) (hx : x<1) :
    completeTailMoment n p x (fun k : ℕ => p*n<(k:ℝ)) ≤ 1/√(1-x) := by
  rw [upperMoment_reflection hn]
  exact agrawal_lower_near_one_closed hn (by linarith) (by linarith) hx0 hx

#print axioms upperMoment_reflection
#print axioms agrawal_lower_near_one_closed
#print axioms agrawal_upper_near_one_closed
#print axioms agrawal_upper_near_one
end BinomialAngularKL
