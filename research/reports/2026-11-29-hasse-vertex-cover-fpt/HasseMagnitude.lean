import HasseCount

/-! At nonnegative integral matrices the exact coefficients are
natural numbers. A convolution step decreases either total
replication or total population. This bounds the number of bits
needed for a normalized value independently of solve history. -/
namespace HasseCounting
open CoMoMCoefficientGrowth VertexCoverMoments Finsupp MvPowerSeries

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def Entries (D : K → J → ℚ) (B : ℕ) := ∀ k j, ∃ u : ℕ, u ≤ B ∧ D k j = u

def Small (a : ℚ) (L : ℕ) := ∃ x : ℕ, x ≤ L ∧ a = x

theorem Small.mono {a : ℚ} {L U : ℕ} (h : Small a L) (g : L ≤ U) : Small a U := by
  obtain ⟨x,b,rfl⟩ := h
  exact ⟨x,b.trans g,rfl⟩

theorem Small.add {a b : ℚ} {L U : ℕ} (h : Small a L) (g : Small b U) :
    Small (a+b) (L+U) := by
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨y,g,rfl⟩ := g
  exact ⟨x+y,Nat.add_le_add h g,(Nat.cast_add _ _).symm⟩

theorem Small.mul {a b : ℚ} {L U : ℕ} (h : Small a L) (g : Small b U) :
    Small (a*b) (L*U) := by
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨y,g,rfl⟩ := g
  exact ⟨x*y,Nat.mul_le_mul h g,(Nat.cast_mul _ _).symm⟩

theorem small_sum {A : Type} [Fintype A] (f : A → ℚ) {L : ℕ} (h : ∀ i, Small (f i) L) :
    Small (∑ i, f i) (Fintype.card A * L) := by
  unfold Small at h
  choose v b e using h
  refine ⟨∑ i, v i,?_,?_⟩
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => b i)
  · rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => e i

theorem bump_sum (m : K → ℕ) (k : K) : (∑ i, bump m k i) = (∑ i, m i) + 1 := by
  have e (i) : bump m k i = m i + if i = k then 1 else 0 := by
    by_cases h : i = k
    · subst i; simp [bump]
    · simp [bump,h]
  simp [e,Finset.sum_add_distrib]

omit [Fintype K] in
theorem predecessor (m : K → ℕ) (h : m ≠ 0) : ∃ k u, m = bump u k := by
  obtain ⟨k,g⟩ := Function.ne_iff.mp h
  refine ⟨k,Function.update m k (m k-1),?_⟩
  funext i
  by_cases e : i = k
  · subst i
    change m k ≠ 0 at g
    simp [bump,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr g)]
  · simp [bump,e]

theorem coefficients_small {D : K → J → ℚ} {B : ℕ} (h : Entries D B)
    (s : ℕ) (m : K → ℕ) (n : J →₀ ℕ) (bound : (∑ i, m i) + populationDegree n ≤ s) :
    Small (G D m n) ((1+Fintype.card J * B)^s) := by
  induction s using Nat.strong_induction_on generalizing m n with
  | h s ih =>
    by_cases z : m = 0
    · subst m
      simp only [G,moments,Pi.zero_apply,pow_zero,Finset.prod_const_one,coeff_one]
      split
      · exact ⟨1,Nat.succ_le_of_lt (by positivity),Nat.cast_one.symm⟩
      · exact ⟨0,Nat.zero_le _,Nat.cast_zero.symm⟩
    obtain ⟨k,u,rfl⟩ := predecessor m z
    rw [bump_sum] at bound
    cases s with
    | zero => omega
    | succ s =>
      have base := ih s (by omega) u n (by omega)
      have prior (j : J) : Small (prev D (bump u k) n j) ((1+Fintype.card J*B)^s) := by
        unfold prev
        split
        next ok =>
          apply ih s (by omega)
          have e := degreeAdd (n - single j 1) (single j 1)
          rw [tsub_add_cancel_of_le ok,degreeSingle] at e
          rw [bump_sum]
          omega
        · exact ⟨0,Nat.zero_le _,Nat.cast_zero.symm⟩
      rw [ceCoeff,pow_succ',Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
      exact base.add (small_sum _ fun j => Small.mul (h k j) (prior j))

theorem signed_small {D : K → J → ℚ} {B : ℕ} (h : Entries D B) (m : K → ℕ)
    (n : J →₀ ℤ) (s : ℕ) (b : (∑ i, m i) + populationDegree (CoMoMActualStep.natPop n) ≤ s) :
    Small (signedG D m n) (2^((1+Fintype.card J*B)*s)) := by
  unfold signedG
  split
  · rw [pow_mul]
    exact (coefficients_small h s m _ b).mono (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
  · exact ⟨0,Nat.zero_le _,Nat.cast_zero.symm⟩

end HasseCounting
