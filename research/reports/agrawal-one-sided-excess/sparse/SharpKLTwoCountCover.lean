import SharpKLLeaf
import SharpKLBoxCover
import Mathlib.Tactic.NormNum

namespace SharpKL
open SharpKL.Cover Real

def withinReal (Q : Nat) (b : Box) (p a : ℝ) : Prop :=
  (b.pLo:ℝ)/(Q:ℝ) ≤ p ∧ p ≤ (b.pHi:ℝ)/(Q:ℝ) ∧
  (b.aLo:ℝ)/(tiltScale17:ℝ) ≤ a ∧ a ≤ (b.aHi:ℝ)/(tiltScale17:ℝ)

theorem scaledTreeSound {Q : Nat} (leafOK : Box → Bool) (target : ℝ → ℝ → Prop)
    (leafSound : ∀ b p a, leafOK b = true → withinReal Q b p a → target p a)
    (t : Tree) (b : Box) (p a : ℝ) (pass : check leafOK t b = true)
    (inside : withinReal Q b p a) : target p a := by
  induction t generalizing b with
  | leaf => exact leafSound b p a pass inside
  | splitP m l r hl hr =>
      simp only [check,Bool.and_eq_true] at pass
      rcases inside with ⟨pL,pH,aL,aH⟩
      rcases le_total ((m:ℝ)/(Q:ℝ)) p with h | h
      · exact hr _ pass.2 ⟨h,pH,aL,aH⟩
      · exact hl _ pass.1 ⟨pL,h,aL,aH⟩
  | splitA m l r hl hr =>
      simp only [check,Bool.and_eq_true] at pass
      rcases inside with ⟨pL,pH,aL,aH⟩
      rcases le_total ((m:ℝ)/(tiltScale17:ℝ)) a with h | h
      · exact hr _ pass.2 ⟨pL,pH,h,aH⟩
      · exact hl _ pass.1 ⟨pL,pH,aL,h⟩

def censusLeafOK (n Q : Nat) (b : Box) : Bool :=
  decide (0<n ∧ n≤2^129 ∧ Q≤2^129 ∧ 0<b.pLo ∧ b.pLo≤b.pHi ∧ b.pHi<Q ∧
    1000*leafUpper18 n b.pLo b.pHi Q b.aLo b.aHi < 735*capScale18)

theorem censusLeafOK_sound {n Q : Nat} {b : Box} {p a : ℝ}
    (h : censusLeafOK n Q b = true) (inside : withinReal Q b p a) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a) ≤ (735:ℝ)/1000 := by
  have h' : 0<n ∧ n≤2^129 ∧ Q≤2^129 ∧ 0<b.pLo ∧ b.pLo≤b.pHi ∧ b.pHi<Q ∧
    1000*leafUpper18 n b.pLo b.pHi Q b.aLo b.aHi < 735*capScale18 := of_decide_eq_true h
  rcases h' with ⟨hn,hnS,hqS,hp0,hp01,hp1,hVal⟩
  rcases inside with ⟨hpL,hpU,haL,haU⟩
  have h := leafUpper18_original hn hnS hqS hp0 hp01 hp1 hpL hpU haL haU
  have hr : (1000:ℝ)*(leafUpper18 n b.pLo b.pHi Q b.aLo b.aHi:ℝ) <
      (735:ℝ)*(capScale18:ℝ) := by exact_mod_cast hVal
  exact h.trans ((div_le_div_iff₀ (by norm_num [capScale18]) (by norm_num)).2
    (by simpa only [mul_comm] using hr.le))

def n2Tree : Tree := (.splitA 22528 .leaf (.splitA 53248 .leaf (.splitP 16888498602639360 .leaf (.splitA 81920 (.splitP 99079191802150912 .leaf (.splitA 61440 .leaf (.splitP 234187180623265792 (.splitP 144115188075855872 .leaf (.splitA 65536 .leaf (.splitA 73728 .leaf .leaf))) (.splitA 65536 .leaf (.splitP 360287970189639680 (.splitP 270215977642229760 .leaf .leaf) .leaf))))) (.splitP 99079191802150912 .leaf (.splitP 234187180623265792 (.splitA 106496 (.splitP 144115188075855872 .leaf (.splitA 90112 .leaf (.splitP 180143985094819840 .leaf .leaf))) (.splitP 144115188075855872 .leaf (.splitP 180143985094819840 .leaf .leaf))) (.splitP 360287970189639680 (.splitA 106496 (.splitA 90112 (.splitP 270215977642229760 .leaf .leaf) (.splitP 270215977642229760 .leaf (.splitP 288230376151711744 .leaf (.splitA 98304 .leaf .leaf)))) (.splitP 270215977642229760 .leaf (.splitP 288230376151711744 .leaf (.splitA 114688 .leaf (.splitP 324259173170675712 .leaf .leaf))))) (.splitA 106496 (.splitP 468374361246531584 (.splitA 90112 .leaf (.splitP 396316767208603648 .leaf .leaf)) .leaf) (.splitP 468374361246531584 (.splitP 396316767208603648 (.splitA 114688 .leaf .leaf) (.splitA 114688 .leaf (.splitP 432345564227567616 .leaf .leaf))) (.splitA 114688 .leaf (.splitP 504403158265495552 .leaf (.splitA 122880 .leaf .leaf))))))))))))

def n2Root : Box := ⟨1,576460752303423488,3840,131072⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem n2Tree_pass : check (censusLeafOK 2 (2^60)) n2Tree n2Root = true := by
  simp only [n2Tree,n2Root,check,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem n2_inward_rectangle {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2) (haL : (1:ℝ)/32 ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 2 p) (1-a) ≤ (735:ℝ)/1000 := by
  apply scaledTreeSound (Q:=2^60) (censusLeafOK 2 (2^60)) (fun p a =>
    2*a*sqrt a*deriv (signedMoment 2 p) (1-a) ≤ (735:ℝ)/1000)
    (fun _ _ _ h hi => censusLeafOK_sound h hi) n2Tree n2Root p a n2Tree_pass
  unfold withinReal n2Root
  norm_num [tiltScale17]
  exact ⟨by norm_num at hpL ⊢; exact hpL,hpU,(by norm_num : (15:ℝ)/512≤1/32).trans haL,haU⟩

#print axioms scaledTreeSound
#print axioms censusLeafOK_sound
#print axioms n2Tree_pass
#print axioms n2_inward_rectangle

theorem n2_inward_rectangle_sharp {p a : ℝ}
    (hpL : (1:ℝ)/2^60 ≤ p) (hpU : p ≤ 1/2) (haL : (1:ℝ)/32 ≤ a) (haU : a ≤ 1) :
    2*a*sqrt a*deriv (signedMoment 2 p) (1-a) ≤ 2/exp 1 := by
  apply (n2_inward_rectangle hpL hpU haL haU).trans
  apply (le_div_iff₀ (exp_pos _)).2
  have h : exp (1:ℝ)<272/100 := Real.exp_one_lt_d9.trans (by norm_num)
  linarith only [h]

#print axioms n2_inward_rectangle_sharp
end SharpKL
