namespace BinomialAngularKL
open MeasureTheory Real Set
open scoped BigOperators

noncomputable def tiltedTerm (n : ℕ) (p x : ℝ) (k : ℕ) : ℝ :=
  binMass p k (n-k)*exp (x*(n:ℝ)*bernKL ((k:ℝ)/n) p)

noncomputable def tiltedSum (n : ℕ) (p x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), tiltedTerm n p x k

theorem tiltedSum_zero (n : ℕ) (x : ℝ) : tiltedSum n 0 x = 1 := by
  unfold tiltedSum
  rw [Finset.sum_eq_single (0:ℕ)]
  · simp [tiltedTerm,binMass,bernKL]
  · intro i hi hne
    simp [tiltedTerm,binMass,zero_pow hne]
  · simp

theorem tiltedSum_one (n : ℕ) (x : ℝ) : tiltedSum n 1 x = 1 := by
  by_cases hn : n=0
  · subst n
    simp [tiltedSum,tiltedTerm,binMass]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  unfold tiltedSum
  rw [Finset.sum_eq_single n]
  · simp [tiltedTerm,binMass,bernKL,div_self hn']
  · intro i hi hne
    have hle : i<n := by
      have h := Finset.mem_range.mp hi
      omega
    have h : n-i≠0 := by omega
    simp [tiltedTerm,binMass,zero_pow h]
  · simp

theorem binMass_reflect (p : ℝ) (k l : ℕ) :
    binMass (1-p) l k = binMass p k l := by
  unfold binMass
  rw [Nat.add_comm l k,← Nat.choose_symm_add (a:=k) (b:=l),show 1-(1-p)=p by ring]
  ring

theorem bernKL_reflect_fixture (p q : ℝ) :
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
  rw [show n-(n-k)=k by omega,binMass_reflect,hc,bernKL_reflect_fixture]
end BinomialAngularKL
