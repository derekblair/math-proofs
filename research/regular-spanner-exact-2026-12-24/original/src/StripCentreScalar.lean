
import StripCaseB
open Finset
namespace WindowStructure
theorem stripG_sum_credit {ι : Type*} (S : Finset ι) (e : ι → ℕ) (δ : ℕ) :
    ∑ i ∈ S, (stripG (e i)+min δ (e i)) ≤
    stripG (∑ i ∈ S,e i)+min δ (∑ i ∈ S,e i)+(if 2≤(∑ i ∈ S,e i) then 1 else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [stripG]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    let a:=e i
    let b:=∑ x ∈ S,e x
    change stripG a+min δ a+(∑ x ∈ S,(stripG (e x)+min δ (e x)))≤
      stripG (a+b)+min δ (a+b)+(if 2≤a+b then 1 else 0)
    change (∑ x ∈ S,(stripG (e x)+min δ (e x)))≤
      stripG b+min δ b+(if 2≤b then 1 else 0) at ih
    have hm := stripG_merge_credit a b δ
    by_cases h : a=1 ∧ b=1
    · rw [ite_eq_left h] at hm
      have hb : ¬ 2≤b := by omega
      have hab : 2≤a+b := by omega
      rw [ite_eq_right hb] at ih
      rw [ite_eq_left hab]
      omega
    · rw [ite_eq_right h] at hm
      by_cases hb : 2≤b
      · rw [ite_eq_left hb] at ih
        rw [ite_eq_left (show 2≤a+b by omega)]
        omega
      · rw [ite_eq_right hb] at ih
        split <;> omega
#print axioms stripG_sum_credit

theorem stripG_prod_extra (a b e : ℕ) (h : a+b≤e) :
    2*a*b+a+b≤stripG e := by
  rcases le_total a b with hab|hba
  · have hp := stripG_prod (a:=a+1) (b:=b) (e:=e) (by omega)
    nlinarith
  · have hp := stripG_prod (a:=a) (b:=b+1) (e:=e) (by omega)
    nlinarith
#print axioms stripG_prod_extra

theorem stripG_component_bound (a c r x q e δ : ℕ)
    (hsize : a+c+r+x≤e+1) (hq : q≤c) (hqe : q≤e)
    (hq0 : r+x=0 → q=0) :
    2*a*c+q+a*x+c*r+min δ a*x+min δ c*r≤stripG e+min δ e := by
  let D := min δ e
  change 2*a*c+q+a*x+c*r+min δ a*x+min δ c*r≤stripG e+D
  have ha:=min_le_right δ a
  have hc:=min_le_right δ c
  have haX:=Nat.mul_le_mul_right x ha
  have hcR:=Nat.mul_le_mul_right r hc
  by_cases hk : r+x=0
  · have hr : r=0 := by omega
    have hx : x=0 := by omega
    have hq' := hq0 hk
    subst r; subst x; subst q
    simp only [Nat.mul_zero,Nat.add_zero]
    have hp:=stripG_prod (a:=a) (b:=c) (e:=e) (by omega)
    omega
  have haD : min δ a≤D := min_le_min_left _ (by omega)
  have hcD : min δ c≤D := min_le_min_left _ (by omega)
  have haDX:=Nat.mul_le_mul_right x haD
  have hcDR:=Nat.mul_le_mul_right r hcD
  by_cases hk1 : r+x=1
  · rcases (show r=0 ∧ x=1 ∨ r=1 ∧ x=0 by omega) with ⟨hr,hx⟩|⟨hr,hx⟩
    · subst r; subst x
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero] at *
      have hp:=stripG_prod_extra a c e (by omega)
      omega
    · subst r; subst x
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero] at *
      have hp:=stripG_prod (a:=a+1) (b:=c) (e:=e) (by omega)
      nlinarith
  have hp:=stripG_prod (a:=a+r) (b:=c+x) (e:=e) (by omega)
  by_cases hqsmall : q≤2*r*x+D
  · nlinarith
  have hcd : D≤c := by omega
  by_cases hr : 1≤r
  · have hmul:=Nat.mul_le_mul_right r hcd
    have hmul2:=Nat.mul_le_mul_left (c-D) hr
    have heq : (c-D)*r+D*r=c*r := by rw [←Nat.add_mul,Nat.sub_add_cancel hcd]
    nlinarith
  have hr0 : r=0 := by omega
  subst r
  simp only [Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.mul_zero] at *
  by_cases hac : q≤a
  · have had : D≤a := by omega
    have hmul2:=Nat.mul_le_mul_left (a-D) (show 1≤x by omega)
    have heq : (a-D)*x+D*x=a*x := by rw [←Nat.add_mul,Nat.sub_add_cancel had]
    have hsub : a-D+D=a := Nat.sub_add_cancel had
    simp only [Nat.mul_one] at hmul2
    nlinarith
  have hmod:=Nat.mod_add_div x 2
  have hml:=Nat.mod_lt x (by decide : 0<2)
  let j:=x/2
  rcases (show x%2=0 ∨ x%2=1 by omega) with hp0|hp1
  · have hx : x=2*j := by dsimp [j]; omega
    have hj : 1≤j := by omega
    have hp2:=stripG_prod (a:=a+j) (b:=c+j) (e:=e) (by omega)
    have hmul:=Nat.mul_le_mul_left (2*j) hcd
    have hmul2:=Nat.mul_le_mul_left (2*j-1) hcd
    have heq1 : (2*j-1)*c+c=2*j*c := by calc
      _ = ((2*j-1)+1)*c := by ring
      _ = _ := by rw [show 2*j-1+1=2*j by omega]
    have heq2 : (2*j-1)*D+D=2*j*D := by calc
      _ = ((2*j-1)+1)*D := by ring
      _ = _ := by rw [show 2*j-1+1=2*j by omega]
    rw [hx] at haDX ⊢
    nlinarith
  · have hx : x=2*j+1 := by dsimp [j]; omega
    have hp2:=stripG_prod (a:=a+j+1) (b:=c+j) (e:=e) (by omega)
    have hmul:=Nat.mul_le_mul_left (2*j) hcd
    rw [hx] at haDX ⊢
    nlinarith
#print axioms stripG_component_bound

end WindowStructure
