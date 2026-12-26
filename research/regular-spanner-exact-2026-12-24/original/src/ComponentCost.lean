import K5Original
open Finset Classical
namespace ShapeReduction
variable {I : Type*} [Fintype I] [DecidableEq I]
omit [DecidableEq I] in
theorem component_cost_identity (k n e : ℕ) (c t r w ec : I → ℕ)
    (hn : n = ∑ i, c i) (he : e = ∑ i, ec i)
    (hc : ∀ i, c i = (k+1)*t i+r i)
    (hw : ∀ i, w i+c i=ec i+t i) :
    e+n/(k+1)=n+(∑ i,r i)/(k+1)+(∑ i,w i) := by
  have hsum : n=(k+1)*(∑ i,t i)+(∑ i,r i) := by
    rw [hn]
    simp_rw [hc]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hdiv : n/(k+1)=(∑ i,t i)+(∑ i,r i)/(k+1) := by
    rw [hsum, Nat.mul_add_div (by omega : 0<k+1)]
  have hcst : (∑ i,w i)+n=e+(∑ i,t i) := by
    rw [hn,he,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hw i)
  omega

theorem cheap_component_unique (k n e : ℕ) (c t r w ec : I → ℕ)
    (hn : n = ∑ i, c i) (he : e = ∑ i, ec i)
    (hc : ∀ i, c i = (k+1)*t i+r i)
    (hr : ∀ i, r i≤k)
    (hw : ∀ i, w i+c i=ec i+t i)
    (hlarge : ∀ i, r i≠0 → k≤2*w i)
    (hres : n%(k+1)≠0) (hcheap : e+n/(k+1)<n+k) :
    ∃ i, r i=n%(k+1) ∧ (∀ j, j≠i→ r j=0) ∧
      e+n/(k+1)=n+(∑ j,w j) := by
  have hidentity:=component_cost_identity k n e c t r w ec hn he hc hw
  have hsum : n=(k+1)*(∑ i,t i)+(∑ i,r i) := by
    rw [hn]
    simp_rw [hc]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hrmod : n%(k+1)=(∑ i,r i)%(k+1) := by rw [hsum,Nat.mul_add_mod]
  have hsome : ∃ i, r i≠0 := by
    by_contra! h
    have hz : (∑ i,r i)=0 := Finset.sum_eq_zero (fun i _=>h i)
    simp [hz] at hrmod
    exact hres hrmod
  obtain ⟨i,hi⟩:=hsome
  have hbudget : (∑ j,w j)<k := by
    apply Nat.lt_of_add_lt_add_left (n:=n)
    calc
      n+(∑ j,w j) ≤ n+(∑ j,r j)/(k+1)+(∑ j,w j) := Nat.add_le_add_right (Nat.le_add_right n ((∑ j,r j)/(k+1))) _
      _ = e+n/(k+1) := hidentity.symm
      _ < n+k := hcheap
  have hunique : ∀ j, j≠i→ r j=0 := by
    intro j hji
    by_contra hj
    have hpair : w i+w j≤∑ l,w l := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f:=w)
          (show ({i,j}:Finset I)⊆univ from subset_univ _) (fun l _ _=>Nat.zero_le (w l))
      simpa [Ne.symm hji] using hsub
    have h1:=hlarge i hi
    have h2:=hlarge j hj
    omega
  have hrone : (∑ j,r j)=r i :=
    Finset.sum_eq_single i (fun j _ hj=>hunique j hj) (fun h=>False.elim (h (mem_univ i)))
  have hlt : r i<k+1:=by have := hr i; omega
  have hcarry : (∑ j,r j)/(k+1)=0 := by rw [hrone,Nat.div_eq_of_lt hlt]
  have hri : n%(k+1)=r i := by rw [hrmod,hrone,Nat.mod_eq_of_lt hlt]
  exact ⟨i,hri.symm,hunique,by simpa [hcarry] using hidentity⟩
#print axioms component_cost_identity
#print axioms cheap_component_unique
end ShapeReduction
