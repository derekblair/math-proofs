import SharpKLTwoCountCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpKL
open SharpKL.Cover Real

def residualRoot (aLo : Nat) : Box := ⟨2^24,2^83,aLo,131072⟩

theorem residual_of_tree {n aLo : Nat} (t : Tree)
    (pass : check (censusLeafOK n (2^84)) t (residualRoot aLo) = true)
    (hLo : (aLo:ℝ)/(tiltScale17:ℝ) ≤ 1/(16*(n:ℝ)))
    {p a : ℝ} (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2)
    (haL : (1:ℝ)/(16*(n:ℝ)) ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ 2/exp 1 := by
  have hs : 2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ (735:ℝ)/1000 := by
    apply scaledTreeSound (Q:=2^84) (censusLeafOK n (2^84)) (fun p a =>
      2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ (735:ℝ)/1000)
      (fun _ _ _ h hi => censusLeafOK_sound h hi) t (residualRoot aLo) p a pass
    refine ⟨?_,?_,hLo.trans haL,?_⟩
    · change ((2^24:Nat):ℝ)/((2^84:Nat):ℝ) ≤ p
      norm_num at hpL ⊢
      exact hpL
    · change p ≤ ((2^83:Nat):ℝ)/((2^84:Nat):ℝ)
      norm_num
      exact hpU
    · change a ≤ (131072:ℝ)/(tiltScale17:ℝ)
      norm_num [tiltScale17]
      exact haU
  apply hs.trans
  apply (le_div_iff₀ (exp_pos _)).2
  have h : exp (1:ℝ)<272/100 := Real.exp_one_lt_d9.trans (by norm_num)
  linarith only [h]

#print axioms residual_of_tree
end SharpKL
