import Mathlib
open scoped BigOperators
open Finset
namespace StencilPSD

theorem base4_zero (m : ℕ) (d : Fin m→ℤ)
    (hd : ∀ i,-3 ≤ d i ∧ d i ≤ 3)
    (hz : (∑ i : Fin m,(4:ℤ)^i.val*d i)=0) :
    ∀ i,d i=0 := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    have he : (∑ i : Fin (m+1),(4:ℤ)^i.val*d i)=
        d 0+4*(∑ j : Fin m,(4:ℤ)^j.val*d j.succ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ]
      rw [Finset.mul_sum]
      congr 1
      apply sum_congr rfl
      intro j _
      ring
    rw [he] at hz
    have h0 : d 0=0 := by have := hd 0; omega
    have ht : (∑ j : Fin m,(4:ℤ)^j.val*d j.succ)=0 := by omega
    have hTail:=ih (fun j=>d j.succ) (fun j=>hd j.succ) ht
    intro i
    exact Fin.cases h0 hTail i

theorem base4_vector_zero {V : Type*} (m : ℕ) (d : Fin m→V→ℤ)
    (hd : ∀ i v,-3 ≤ d i v ∧ d i v ≤ 3)
    (hz : ∀ v,(∑ i : Fin m,(4:ℤ)^i.val*d i v)=0) :
    ∀ i v,d i v=0 := by
  intro i v
  exact base4_zero m (fun i=>d i v) (fun i=>hd i v) (hz v) i

end StencilPSD
#print axioms StencilPSD.base4_zero
#print axioms StencilPSD.base4_vector_zero
