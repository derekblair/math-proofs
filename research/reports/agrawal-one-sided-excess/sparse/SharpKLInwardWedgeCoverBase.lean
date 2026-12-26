import SharpKLInwardWedgeNumer

namespace SharpKL
open Real Set
open scoped BigOperators
set_option maxRecDepth 15000

def WedgeBoxCertified (Q₀ Q₁ A₀ A₁ : ℕ) : Prop :=
  ∀ {n : ℕ} {p a : ℝ}, 1024≤n → 0<p → p<1 →
    (n:ℝ)*p∈Icc ((Q₀:ℝ)/6144) ((Q₁:ℝ)/6144) →
    a∈Icc ((A₀:ℝ)/16384) ((A₁:ℝ)/16384) →
    (3/8)*((n:ℝ)*p)≤a →
    2*sqrt a*(∑ j ∈ Finset.range 768, fittedMass n j*gatedKernel n j p a)≤16/25

theorem wedgeBox_splitQ {Q₀ M Q₁ A₀ A₁ : ℕ}
    (h₀ : WedgeBoxCertified Q₀ M A₀ A₁) (h₁ : WedgeBoxCertified M Q₁ A₀ A₁) :
    WedgeBoxCertified Q₀ Q₁ A₀ A₁ := by
  intro n p a hn hp hp₁ hQ hA hW
  rcases le_total ((n:ℝ)*p) ((M:ℝ)/6144) with hl|hr
  · exact h₀ hn hp hp₁ ⟨hQ.1,hl⟩ hA hW
  · exact h₁ hn hp hp₁ ⟨hr,hQ.2⟩ hA hW

theorem wedgeBox_splitA {Q₀ Q₁ A₀ M A₁ : ℕ}
    (h₀ : WedgeBoxCertified Q₀ Q₁ A₀ M) (h₁ : WedgeBoxCertified Q₀ Q₁ M A₁) :
    WedgeBoxCertified Q₀ Q₁ A₀ A₁ := by
  intro n p a hn hp hp₁ hQ hA hW
  rcases le_total a ((M:ℝ)/16384) with hl|hr
  · exact h₀ hn hp hp₁ hQ ⟨hA.1,hl⟩ hW
  · exact h₁ hn hp hp₁ hQ ⟨hr,hA.2⟩ hW

theorem wedgeBox_skip {Q₀ Q₁ A₀ A₁ : ℕ}
    (h : (A₁:ℝ)/16384<(3/8)*((Q₀:ℝ)/6144)) :
    WedgeBoxCertified Q₀ Q₁ A₀ A₁ := by
  intro n p a _ _ _ hQ hA hW
  exfalso
  linarith only [h,hQ.1,hA.2,hW]

theorem wedgeBox_leaf {P₀ P₁ Q A₀ A₁ Q₀ Q₁ : ℕ}
    (hP₀ : 0<P₀) (hP₁ : 0<P₁) (hQ : 0<Q) (hs : Q≤192*P₀)
    (he₀ : (Q₀:ℝ)/6144=(P₀:ℝ)/(Q:ℝ)) (he₁ : (Q₁:ℝ)/6144=(P₁:ℝ)/(Q:ℝ))
    (ok : 25*wedgePrefixNumer18 P₀ P₁ Q A₀ A₁ 16384≤16*capScale18^3) :
    WedgeBoxCertified Q₀ Q₁ A₀ A₁ := by
  intro n p a hn hp hp₁ hq ha _
  rw [he₀,he₁] at hq
  apply (wedgePrefixNumer18_sound hn hP₀ hP₁ hQ (by decide) hs hp hp₁ hq ha).trans
  have hcr : (0:ℝ)<capScale18 := by norm_num [capScale18]
  apply (div_le_div_iff₀ (pow_pos hcr _) (by norm_num : (0:ℝ)<25)).2
  exact_mod_cast (by simpa only [Nat.mul_comm 25] using ok)

theorem wedge_numeric_of_mem {l : List ℕ} {x : ℕ}
    (ok : l.all (fun z => decide (25*z≤16*capScale18^3))=true)
    (hm : x∈l) : 25*x≤16*capScale18^3 :=
  of_decide_eq_true ((List.all_eq_true.mp ok) x hm)

#print axioms wedgeBox_leaf
end SharpKL
