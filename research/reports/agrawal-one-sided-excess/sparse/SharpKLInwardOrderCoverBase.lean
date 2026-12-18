import SharpKLInwardOrderTerminal
import SharpKLInwardCoverBase

namespace SharpKL
open Real Set

/-- The covering tree uses exact dyadic coordinates, independent of the
per-leaf denominators used by the numerical evaluation. -/
def InwardOrderBoxCertified (P₀ P₁ T₀ T₁ : ℕ) : Prop :=
    ∀ {n : ℕ} {p a : ℝ}, 0<n → 0≤a → 1024≤(n:ℝ) →
      p∈Icc ((P₀:ℝ)/2^99) ((P₁:ℝ)/2^99) →
      a*(n:ℝ)∈Icc ((T₀:ℝ)/64) ((T₁:ℝ)/64) →
      2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1

theorem inwardOrderBox_splitP {P₀ M P₁ T₀ T₁ : ℕ}
    (h₀ : InwardOrderBoxCertified P₀ M T₀ T₁) (h₁ : InwardOrderBoxCertified M P₁ T₀ T₁) :
    InwardOrderBoxCertified P₀ P₁ T₀ T₁ := by
  intro n p a hn ha hB hP hT
  rcases le_total p ((M:ℝ)/2^99) with hl|hr
  · exact h₀ hn ha hB ⟨hP.1,hl⟩ hT
  · exact h₁ hn ha hB ⟨hr,hP.2⟩ hT

theorem inwardOrderBox_splitT {P₀ P₁ T₀ M T₁ : ℕ}
    (h₀ : InwardOrderBoxCertified P₀ P₁ T₀ M) (h₁ : InwardOrderBoxCertified P₀ P₁ M T₁) :
    InwardOrderBoxCertified P₀ P₁ T₀ T₁ := by
  intro n p a hn ha hB hP hT
  rcases le_total (a*(n:ℝ)) ((M:ℝ)/64) with hl|hr
  · exact h₀ hn ha hB hP ⟨hT.1,hl⟩
  · exact h₁ hn ha hB hP ⟨hr,hT.2⟩

theorem inwardOrderBox_leaf {P₀ P₁ Q A₀ A₁ B N J U₀ U₁ V₀ V₁ : ℕ}
    (hp₀ : 0<P₀) (hp₁ : P₁<Q) (hHalf : 2*P₁≤Q) (hB : 0<B)
    (hN : 0<N) (hJ : 0<J) (hJb : 2*J≤2^129) (hSize : Q*(2*N^2)≤2^129) (hQb : Q≤2^129)
    (eP₀ : (U₀:ℝ)/2^99=(P₀:ℝ)/(Q:ℝ)) (eP₁ : (U₁:ℝ)/2^99=(P₁:ℝ)/(Q:ℝ))
    (eA₀ : (V₀:ℝ)/64=(A₀:ℝ)/(B:ℝ)) (eA₁ : (V₁:ℝ)/64=(A₁:ℝ)/(B:ℝ))
    (ok : 10000*inwardOrderTerminalNumer P₀ P₁ Q A₀ A₁ B 1024 N J≤7357*inwardTerminalDen N) :
    InwardOrderBoxCertified U₀ U₁ V₀ V₁ := by
  intro n p a hn ha hMass hP hT
  rw [eP₀,eP₁] at hP
  rw [eA₀,eA₁] at hT
  have hh := inwardOrderTerminalNumer_sound hn hp₀ hp₁ hHalf hB (by decide : 0<(1024:ℕ)) hN hJ hJb
    hSize hQb hP ha hT (by simpa using hMass)
  apply hh.trans
  apply le_trans _ inward_decimal_lt_sharp.le
  have hDenN : 0 < inwardTerminalDen N := by
    unfold inwardTerminalDen
    exact Nat.mul_pos hN (by decide)
  have hDen : (0:ℝ) < inwardTerminalDen N := by exact_mod_cast hDenN
  apply (div_le_div_iff₀ hDen (by norm_num : (0:ℝ)<10000)).2
  have hOk : (10000:ℝ)*(inwardOrderTerminalNumer P₀ P₁ Q A₀ A₁ B 1024 N J:ℝ)≤
      (7357:ℝ)*(inwardTerminalDen N:ℝ) := by exact_mod_cast ok
  simpa only [mul_comm (10000:ℝ)] using hOk

#print axioms inwardOrderBox_leaf
end SharpKL
