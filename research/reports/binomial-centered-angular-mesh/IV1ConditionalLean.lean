
namespace BinomialAngularKL
open Real BigOperators

theorem tiltedSum_literal (n : ℕ) (p x : ℝ) :
    tiltedSum n p x =
      ∑ k ∈ Finset.range (n+1), countMass n p k *
        exp (x*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) := by
  simp only [tiltedSum,tiltedTerm,countMass,mul_assoc]

/-- Exactly the finite subset of the literal conjecture still needed
by the independently verified analytic regimes. -/
def IV1FiniteSparse : Prop :=
  ∀ {n : ℕ} {p a : ℝ}, 0<n → n<5600 → 0<p → p≤1/2 →
    (n:ℝ)*p*(1-p)≤400 → 1/6≤a → a≤7/8 →
    (∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p))) ≤ AgrawalIV1.rateBound a

theorem agrawal_IV1_of_finite_sparse (finite : IV1FiniteSparse)
    {n : ℕ} {p x : ℝ} (hn : 1≤n) (hp : 0≤p) (hp1 : p≤1) (hx : 0≤x) (hx1 : x<1) :
    tiltedSum n p x ≤ 2/sqrt (1-x)-1 := by
  refine agrawal_IV1_assemble 5600 (fun hN hP hP1 hX hX1 =>
    agrawal_IV1_large_tilt hN hP hP1 hX hX1) ?_ ?_ ?_ ?_ hn hp hp1 hx hx1
  · intro n p x hN hP hP1 hX hX1 hV
    have hS : 20 ≤ sqrt ((n:ℝ)*(p*(1-p))) := by
      apply (le_sqrt (by norm_num) (by positivity)).2
      nlinarith
    rw [tiltedSum_literal]
    exact AgrawalIV1.agrawal_IV1_normal_through_five_sixths hN hP hP1 hX hX1 hS
  · intro n p x hN hP hP1 hX hX1 hmid
    rw [tiltedSum_literal] at hmid ⊢
    have hmid' : (∑ k ∈ Finset.range (n+1), countMass n p k *
          exp (((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)/4)) ≤ 2/sqrt (3/4)-1 := by
      have he (v : ℝ) : (1/4:ℝ)*v=v/4 := by ring
      simpa only [he,show (1-1/4:ℝ)=3/4 by norm_num] using hmid
    exact AgrawalIV1.agrawal_IV1_small_from_midpoint hN hP hP1 hX hX1 hmid'
  · intro n p x hN hB hP hP2 hV hX hX1
    rw [tiltedSum_literal]
    have h := finite (a:=1-x) hN hB hP hP2 hV (by linarith) (by linarith)
    rwa [show 1-(1-x)=x by ring,AgrawalIV1.rateBound] at h
  · intro n p x _ hB hP hP2 hV hX hX1
    rw [tiltedSum_literal]
    have h := AgrawalIV1.agrawal_IV1_sparse_from_5600 (a:=1-x) hB hP hP2 hV (by linarith) (by linarith)
    rwa [show 1-(1-x)=x by ring,AgrawalIV1.rateBound] at h

#print axioms agrawal_IV1_of_finite_sparse
end BinomialAngularKL
