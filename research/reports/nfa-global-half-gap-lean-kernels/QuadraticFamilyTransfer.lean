import ExactShortening
import SquareScale

namespace NfaQuadraticTransfer
open GlobalGapWords GlobalGapShortening NfaSquareScale

variable {Q Alphabet : Type*} [Fintype Q] [DecidableEq Q] [Fintype Alphabet]

/-- Feed genuinely accepted, quadratic-length words in one residue through
the uniform exact shortening theorem. No approximation of lengths is used. -/
theorem admissible_quadratic_family
    (A : Alphabet → Matrix Q Q ℕ) (I F : Finset Q) :
    ∃ threshold period K : ℕ, 0 < period ∧ 0 < K ∧
      ∀ (d residue C : ℕ) (family : ℕ → List Alphabet), 1 ≤ d →
      (∀ D ≥ 1,
        D*D ≤ (family D).length ∧
        (family D).length ≡ residue [MOD period] ∧
        0 < score A I F (family D) ∧
        score A I F (family D) ≤ C*(D+1)^(2*d-1)) →
      ∀ n : ℕ, threshold ≤ n → 1 ≤ n → n ≡ residue [MOD period] →
        ∃ v : List Alphabet, v.length=n ∧ 0 < score A I F v ∧
          (score A I F v : ℝ) ≤ ((K:ℝ)*C*3^(2*d-1))*(n:ℝ)^(d-1)*Real.sqrt n := by
  obtain ⟨c,p,K,hp,hK,hshort⟩ := accepted_exact_residue_shortening A I F
  refine ⟨c,p,K,hp,hK,?_⟩
  intro d residue C family hd hf n hcn h1 hres
  let D := scale n
  have hD : 1≤D := by unfold D scale; omega
  obtain ⟨hlen,hmod,hpos,hcost⟩ := hf D hD
  obtain ⟨v,hv,hvpos,hvcost⟩ := hshort (family D) n hcn
    ((covers n).trans hlen) (hmod.trans hres.symm) hpos
  have hcost' : (score A I F (family D) : ℝ) ≤ (C:ℝ)*((scale n:ℝ)+1)^(2*d-1) := by
    exact_mod_cast hcost
  have hv' : (score A I F v : ℝ) ≤ (K:ℝ)*(score A I F (family D) : ℝ) := by
    exact_mod_cast hvcost
  exact ⟨v,hv,hvpos,transfer_bound h1 hd _ _ _ _ (by positivity) (by positivity) hcost' hv'⟩

#print axioms admissible_quadratic_family
end NfaQuadraticTransfer
