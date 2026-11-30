import QuadraticFamilyTransfer

namespace NfaResidueDichotomy
open GlobalGapWords NfaQuadraticTransfer
variable {Q Alphabet : Type*} [Fintype Q] [DecidableEq Q] [Fintype Alphabet]

/-- A single sufficiently long and sufficiently low-score word in a residue
class is enough for its eventual low branch, if it produces the pump family.
If no such word exists, every accepted word in the class has top-degree score.
The high branch is an exact integer inequality, with no rounding. -/
theorem of_family_constructor
    (A : Alphabet → Matrix Q Q ℕ) (I F : Finset Q)
    (d : ℕ) (hd : 1≤d) :
    ∃ p : ℕ, 0<p ∧
      ∀ H budget : ℕ,
      ((∀ w : List Alphabet, H≤w.length → 0<score A I F w →
          score A I F w * budget < w.length^d →
          ∃ C : ℕ, ∃ family : ℕ → List Alphabet, ∀ D ≥ 1,
            D*D ≤ (family D).length ∧
            (family D).length ≡ w.length [MOD p] ∧
            0<score A I F (family D) ∧
            score A I F (family D) ≤ C*(D+1)^(2*d-1)) →
      ∀ residue : ℕ,
        (∀ w : List Alphabet, H≤w.length → w.length ≡ residue [MOD p] →
          0<score A I F w → w.length^d ≤ score A I F w * budget) ∨
        (∃ N : ℕ, ∃ B : ℝ, 0≤B ∧ ∀ n : ℕ, N≤n → n ≡ residue [MOD p] →
          ∃ v : List Alphabet, v.length=n ∧ 0<score A I F v ∧
            (score A I F v : ℝ) ≤ B*(n:ℝ)^(d-1)*Real.sqrt n)) := by
  obtain ⟨c,p,K,hp,hK,htransfer⟩ := admissible_quadratic_family A I F
  refine ⟨p,hp,?_⟩
  intro H budget hconstruct residue
  by_cases hs : ∃ w : List Alphabet, H≤w.length ∧ w.length ≡ residue [MOD p] ∧
      0<score A I F w ∧ score A I F w * budget < w.length^d
  · obtain ⟨w,hH,hr,ha,hs⟩ := hs
    obtain ⟨C,family,hf⟩ := hconstruct w hH ha hs
    right
    refine ⟨max c 1, (K:ℝ)*C*3^(2*d-1), by positivity, ?_⟩
    intro n hn hnres
    exact htransfer d w.length C family hd hf n ((le_max_left c 1).trans hn)
      ((le_max_right c 1).trans hn) (hnres.trans hr.symm)
  · left
    intro w hw hr ha
    exact Nat.le_of_not_gt (fun hlt => hs ⟨w,hw,hr,ha,hlt⟩)

#print axioms of_family_constructor
end NfaResidueDichotomy
