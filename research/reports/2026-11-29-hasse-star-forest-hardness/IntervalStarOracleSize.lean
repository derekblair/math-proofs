import IntervalStarHasse
import IntervalStarConstruction
import IntervalPrimeFilter

open scoped BigOperators

namespace IntervalStarOracleSize

open IntervalStarHasse IntervalStarConstruction

variable {E : Type*} [Fintype E] {K : ℕ}

def starLeaves (d : E → ℕ) (e : E) := Fin (d e-1)

noncomputable def beta (dst : E → Option (Fin K)) (d : E → ℕ) (t : ℕ) : ℤ := by
  classical
  exact ∑ e, if ∃ i : Fin K, dst e = some i ∧ i.val ≤ t then (d e : ℤ) else 0

noncomputable def sinkMass (dst : E → Option (Fin K)) (d : E → ℕ) : ℤ := by
  classical
  exact ∑ e, if dst e=none then (d e : ℤ) else 0

noncomputable def dummyLeaves (p : ℕ) (T : ℤ) (dst : E → Option (Fin K))
    (d : E → ℕ) (i : Fin K) :=
  Fin (pad (p : ℤ) T (beta dst d) i.val).toNat

abbrev Oracle (p : ℕ) (T : ℤ) (dst : E → Option (Fin K)) (d : E → ℕ) :=
  Node K E (starLeaves d) (dummyLeaves p T dst d)

abbrev Coord (p : ℕ) (T : ℤ) (dst : E → Option (Fin K)) (d : E → ℕ) :=
  Fin K ⊕ (E ⊕ ((Σ e, starLeaves d e) ⊕ (Σ i, dummyLeaves p T dst d i)))

noncomputable def oracleEquiv (p : ℕ) (T : ℤ) (dst : E → Option (Fin K)) (d : E → ℕ) :
    Oracle p T dst d ≃ Coord p T dst d where
  toFun
    | .anchor i => .inl i
    | .root e => .inr (.inl e)
    | .pred e l => .inr (.inr (.inl ⟨e,l⟩))
    | .dummy i l => .inr (.inr (.inr ⟨i,l⟩))
  invFun
    | .inl i => .anchor i
    | .inr (.inl e) => .root e
    | .inr (.inr (.inl ⟨e,l⟩)) => .pred e l
    | .inr (.inr (.inr ⟨i,l⟩)) => .dummy i l
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (a|a|a|a) <;> rfl

noncomputable instance fintypeCoord (p : ℕ) (T : ℤ) (dst : E → Option (Fin K)) (d : E → ℕ) :
    Fintype (Coord p T dst d) := by
  unfold Coord starLeaves dummyLeaves
  infer_instance

noncomputable instance fintypeOracle (p : ℕ) (T : ℤ) (dst : E → Option (Fin K)) (d : E → ℕ) :
    Fintype (Oracle p T dst d) :=
  Fintype.ofEquiv (Coord p T dst d) (oracleEquiv p T dst d).symm

theorem rawOracleCard (p : ℕ) (T : ℤ) (dst : E → Option (Fin K))
    (d : E → ℕ) (hd : ∀ e, 0 < d e) :
    Fintype.card (Oracle p T dst d) =
      K + (∑ e, d e) + ∑ i : Fin K, (pad (p : ℤ) T (beta dst d) i.val).toNat := by
  rw [Fintype.card_congr (oracleEquiv p T dst d)]
  change Fintype.card (Fin K ⊕ (E ⊕ ((Σ e, Fin (d e-1)) ⊕
    (Σ i : Fin K, Fin (pad (p : ℤ) T (beta dst d) i.val).toNat)))) = _
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  have he : Fintype.card E + (∑ e, (d e-1)) = ∑ e, d e := by
    calc
      _ = ∑ e, (1+(d e-1)) := by rw [Finset.sum_add_distrib]; simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        have := hd e
        omega
  omega

theorem totalMass (dst : E → Option (Fin K)) (d : E → ℕ) :
    (∑ e, (d e : ℤ)) = beta dst d (K-1) + sinkMass dst d := by
  classical
  unfold beta sinkMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases dst e with
  | none => simp
  | some i =>
    have hi : i.val ≤ K-1 := by have := i.isLt; omega
    simp [hi]

/-- Exact size of the actual labelled oracle poset, including all
private predecessors and dummy labels. The result is an integer identity. -/
theorem exactOracleCard (p : ℕ) (T : ℤ) (dst : E → Option (Fin K))
    (d : E → ℕ) (hK : 0 < K) (hd : ∀ e, 0 < d e)
    (hpad : ∀ i : Fin K, 0 ≤ pad (p : ℤ) T (beta dst d) i.val) :
    (Fintype.card (Oracle p T dst d) : ℤ) =
      (K : ℤ)*p - T + sinkMass dst d := by
  rw [rawOracleCard p T dst d hd]
  push_cast
  have hp :
      (∑ i : Fin K, ((pad (p : ℤ) T (beta dst d) i.val).toNat : ℤ)) =
        ∑ i ∈ Finset.range K, pad (p : ℤ) T (beta dst d) i := by
    calc
      _ = ∑ i : Fin K, pad (p : ℤ) T (beta dst d) i.val := by
        apply Finset.sum_congr rfl
        intro i _
        exact Int.toNat_of_nonneg (hpad i)
      _ = _ := by
        rw [Finset.sum_fin_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i hi
        simp [Finset.mem_range.mp hi]
  rw [hp, totalMass]
  have h := prefix_pad (p : ℤ) T (beta dst d) (K-1)
  have hs : K-1+1=K := by omega
  rw [hs] at h
  linarith

section Factorial

variable {p n K : ℕ} [Fact p.Prime]

theorem factorialValue (hlo : K*p ≤ n) (hhi : n < (K+1)*p) (hK : K < p) :
    padicValNat p n.factorial = K := by
  have hp : p.Prime := Fact.out
  let r := n-K*p
  have hn : n = p*K+r := by
    rw [Nat.mul_comm p K]
    dsimp [r]
    omega
  have hr : r < p := by
    dsimp [r]
    rw [Nat.add_mul, Nat.one_mul] at hhi
    omega
  rw [hn, padicValNat_factorial_mul_add K hr, padicValNat_factorial_mul]
  have hd : ¬ p ∣ K.factorial := fun h => (not_le_of_gt hK) ((hp.dvd_factorial).mp h)
  rw [padicValNat.eq_zero_of_not_dvd hd]
  omega

/-- The divided factorial is a genuine integer unit modulo p. -/
theorem factorialUnit (hlo : K*p ≤ n) (hhi : n < (K+1)*p) (hK : K < p) :
    ∃ u : ℕ, n.factorial = p^K*u ∧ (u : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hv := factorialValue hlo hhi hK
  have hD : p^K ∣ n.factorial :=
    (Nat.pow_dvd_iff_le_padicValNat (ne_of_gt hp.one_lt) (Nat.factorial_ne_zero _)).mpr (by omega)
  obtain ⟨u,hu⟩ := hD
  refine ⟨u,hu,?_⟩
  rw [ne_eq,ZMod.natCast_eq_zero_iff]
  rintro ⟨v,hv'⟩
  have hd : p^(K+1) ∣ n.factorial := by
    refine ⟨v,?_⟩
    rw [hu,hv',pow_succ,Nat.mul_assoc]
  have hc := (Nat.pow_dvd_iff_le_padicValNat (ne_of_gt hp.one_lt)
    (Nat.factorial_ne_zero _)).mp hd
  omega

/-- A normalized factorial can be reduced without casting arbitrary
rationals to ZMod. -/
theorem factorialResidue (hlo : K*p ≤ n) (hhi : n < (K+1)*p) (hK : K < p) :
    ∃ z : ZMod p, z ≠ 0 ∧
      IntervalPrimeFilter.Reduces p ((n.factorial : ℚ)/(p : ℚ)^K) z := by
  obtain ⟨u,hu,hz⟩ := factorialUnit hlo hhi hK
  refine ⟨(u : ZMod p),hz,?_⟩
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have he : (n.factorial : ℚ)/(p : ℚ)^K = (u : ℚ) := by
    rw [hu, Nat.cast_mul, Nat.cast_pow]
    field_simp
  rw [he]
  simpa using IntervalPrimeFilter.reducesInt (p := p) (u : ℤ)

end Factorial
/-- The oracle itself has the expected normalization whenever its sink
mass lies in the prescribed half-open band. -/
theorem oracleFactorialResidue (p : ℕ) [Fact p.Prime] (T : ℤ)
    (dst : E → Option (Fin K)) (d : E → ℕ)
    (hK : 0 < K) (hKp : K < p) (hd : ∀ e, 0 < d e)
    (hpad : ∀ i : Fin K, 0 ≤ pad (p : ℤ) T (beta dst d) i.val)
    (hlo : T ≤ sinkMass dst d) (hhi : sinkMass dst d < T+p) :
    let n := Fintype.card (Oracle p T dst d)
    padicValNat p n.factorial = K ∧
      ∃ z : ZMod p, z ≠ 0 ∧
        IntervalPrimeFilter.Reduces p ((n.factorial : ℚ)/(p : ℚ)^K) z := by
  dsimp only
  let n := Fintype.card (Oracle p T dst d)
  have hc := exactOracleCard p T dst d hK hd hpad
  have h₁ : K*p ≤ n := by
    have hh : ((K*p : ℕ) : ℤ) ≤ (n : ℤ) := by
      simp only [Nat.cast_mul, n]
      omega
    exact_mod_cast hh
  have h₂ : n < (K+1)*p := by
    have hh : (n : ℤ) < (((K+1)*p : ℕ) : ℤ) := by
      simpa only [n, Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
        (show (Fintype.card (Oracle p T dst d) : ℤ) < (K : ℤ)*p+p by omega)
    exact_mod_cast hh
  exact ⟨factorialValue h₁ h₂ hKp, factorialResidue h₁ h₂ hKp⟩

end IntervalStarOracleSize

#print axioms IntervalStarOracleSize.exactOracleCard
#print axioms IntervalStarOracleSize.factorialValue
#print axioms IntervalStarOracleSize.factorialResidue

#print axioms IntervalStarOracleSize.oracleFactorialResidue
