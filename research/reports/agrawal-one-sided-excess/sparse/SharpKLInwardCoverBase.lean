import SharpKLInwardTerminal

namespace SharpKL
open Real Set

/-- The covering tree uses exact dyadic coordinates, independent of the
per-leaf denominators used by the numerical evaluation. -/
def InwardBoxCertified (P₀ P₁ T₀ T₁ : ℕ) : Prop :=
    ∀ {n : ℕ} {p a : ℝ}, 0<n → 0≤a → 512≤(n:ℝ)*p →
      p∈Icc ((P₀:ℝ)/2^99) ((P₁:ℝ)/2^99) →
      a*(n:ℝ)∈Icc ((T₀:ℝ)/64) ((T₁:ℝ)/64) →
      2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1

theorem inwardBox_splitP {P₀ M P₁ T₀ T₁ : ℕ}
    (h₀ : InwardBoxCertified P₀ M T₀ T₁) (h₁ : InwardBoxCertified M P₁ T₀ T₁) :
    InwardBoxCertified P₀ P₁ T₀ T₁ := by
  intro n p a hn ha hB hP hT
  rcases le_total p ((M:ℝ)/2^99) with hl|hr
  · exact h₀ hn ha hB ⟨hP.1,hl⟩ hT
  · exact h₁ hn ha hB ⟨hr,hP.2⟩ hT

theorem inwardBox_splitT {P₀ P₁ T₀ M T₁ : ℕ}
    (h₀ : InwardBoxCertified P₀ P₁ T₀ M) (h₁ : InwardBoxCertified P₀ P₁ M T₁) :
    InwardBoxCertified P₀ P₁ T₀ T₁ := by
  intro n p a hn ha hB hP hT
  rcases le_total (a*(n:ℝ)) ((M:ℝ)/64) with hl|hr
  · exact h₀ hn ha hB hP ⟨hT.1,hl⟩
  · exact h₁ hn ha hB hP ⟨hr,hT.2⟩

theorem inward_decimal_lt_sharp : (7357:ℝ)/10000<2/exp 1 := by
  apply (lt_div_iff₀ (exp_pos _)).2
  linarith only [Real.exp_one_lt_d9]

theorem inwardBox_leaf {P₀ P₁ Q A₀ A₁ B N J U₀ U₁ V₀ V₁ : ℕ}
    (hp₀ : 0<P₀) (hp₁ : P₁<Q) (hHalf : 2*P₁≤Q) (hB : 0<B)
    (hN : 0<N) (hJ : 0<J) (hJb : 2*J≤2^129) (hSize : Q*(2*N^2)≤2^129) (hQb : Q≤2^129)
    (eP₀ : (U₀:ℝ)/2^99=(P₀:ℝ)/(Q:ℝ)) (eP₁ : (U₁:ℝ)/2^99=(P₁:ℝ)/(Q:ℝ))
    (eA₀ : (V₀:ℝ)/64=(A₀:ℝ)/(B:ℝ)) (eA₁ : (V₁:ℝ)/64=(A₁:ℝ)/(B:ℝ))
    (ok : 10000*inwardTerminalNumer P₀ P₁ Q A₀ A₁ B 512 N J≤7357*inwardTerminalDen N) :
    InwardBoxCertified U₀ U₁ V₀ V₁ := by
  intro n p a hn ha hMass hP hT
  rw [eP₀,eP₁] at hP
  rw [eA₀,eA₁] at hT
  have hh := inwardTerminalNumer_sound hn hp₀ hp₁ hHalf hB (by decide : 0<(512:ℕ)) hN hJ hJb
    hSize hQb hP ha hT (by simpa using hMass)
  apply hh.trans
  apply le_trans _ inward_decimal_lt_sharp.le
  have hDenN : 0 < inwardTerminalDen N := by
    unfold inwardTerminalDen
    exact Nat.mul_pos hN (by decide)
  have hDen : (0:ℝ) < inwardTerminalDen N := by exact_mod_cast hDenN
  apply (div_le_div_iff₀ hDen (by norm_num : (0:ℝ)<10000)).2
  have hOk : (10000:ℝ)*(inwardTerminalNumer P₀ P₁ Q A₀ A₁ B 512 N J:ℝ)≤
      (7357:ℝ)*(inwardTerminalDen N:ℝ) := by exact_mod_cast ok
  simpa only [mul_comm (10000:ℝ)] using hOk

theorem inward_numeric_of_mem {l : List (Nat × Nat)} {x y : Nat}
    (ok : l.all (fun z => decide (10000*z.1≤7357*z.2))=true)
    (hm : (x,y)∈l) : 10000*x≤7357*y := by
  have hh := (List.all_eq_true.mp ok) (x,y) hm
  exact of_decide_eq_true hh

#print axioms inwardBox_leaf
end SharpKL
