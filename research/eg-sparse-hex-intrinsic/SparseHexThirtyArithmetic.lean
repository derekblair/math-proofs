
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

open scoped BigOperators
namespace SparseHexC8

theorem independent_successor_count {S : Type*} [Fintype S]
    (turn : Equiv.Perm S) (A : Finset S)
    (independent : ∀ s∈A,turn s∉A) :
    2*A.card+Fintype.card S%2≤Fintype.card S := by
  classical
  let B := A.map turn.toEmbedding
  have nd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    exact independent z hz hx
  have hc : (A∪B).card≤Fintype.card S := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint nd] at hc
  simp [B] at hc
  omega

theorem fifty_bound (n chi faces h p l o : Int)
    (euler : 2*faces=n+2*chi)
    (classify : faces=h+p+l)
    (evenBudget : 15*p+o≤3*n)
    (minLength : 6*faces+l≤3*n+p)
    (parityLength : 6*faces+2*l≤3*n+p+o) :
    n≤8*h-50*chi := by omega

theorem packing_bound (n chi faces h p l : Int)
    (euler : 2*faces=n+2*chi) (classify : faces=h+p+l)
    (minLength : 6*faces+l≤3*n+p) :
    n≤2*h+4*p-14*chi := by omega

theorem thirty_from_local {I : Type*} [Fintype I]
    (len k : I→Nat) (n chi : Int)
    (euler : 2*(Fintype.card I : Int)=n+2*chi)
    (incidence : (∑ i,(len i : Int))=3*n)
    (lower : ∀ i,5≤len i)
    (selected : (∑ i,(k i : Int))=5*((Finset.univ.filter (fun i=>len i=5)).card : Int))
    (atPent : ∀ i,len i=5→k i=0)
    (atOther : ∀ i,len i≠5→2*k i+len i%2≤len i)
    (atSeven : ∀ i,len i=7→k i≤2) (noEight : ∀ i,len i≠8) :
    n≤6*((Finset.univ.filter (fun i=>len i=6)).card : Int)-30*chi := by
  classical
  let p (i : I) : Int := if len i=5 then 1 else 0
  let h (i : I) : Int := if len i=6 then 1 else 0
  let l (i : I) : Int := if len i=5 ∨ len i=6 then 0 else 1
  have pcard : (∑ i,p i)=((Finset.univ.filter (fun i=>len i=5)).card : Int) := by
    simp [p,Finset.sum_ite]
  have hcard : (∑ i,h i)=((Finset.univ.filter (fun i=>len i=6)).card : Int) := by
    simp [h,Finset.sum_ite]
  have cls : (Fintype.card I : Int) = (∑ i,h i)+(∑ i,p i)+(∑ i,l i) := by
    rw [← Finset.sum_add_distrib,←Finset.sum_add_distrib]
    trans ∑ i : I,(1 : Int)
    · simp
    · apply Finset.sum_congr rfl
      intro i _
      by_cases p5 : len i=5 <;> by_cases p6 : len i=6 <;> simp_all [p,h,l]
  have row (i : I) : (k i : Int)+5*p i+3*h i+5*l i≤len i := by
    have li := lower i
    by_cases p5 : len i=5
    · have q := atPent i p5
      simp [p,h,l,p5,q]
    have q := atOther i p5
    by_cases p6 : len i=6
    · simp [p,h,l,p5,p6]
      omega
    by_cases p7 : len i=7
    · have j := atSeven i p7
      simp [p,h,l,p5,p6,p7]
      omega
    have p8 := noEight i
    simp [p,h,l,p5,p6]
    omega
  have per₁ (i : I) : (6 : Int)+l i≤len i+p i := by
    have q := lower i
    by_cases p5 : len i=5 <;> by_cases p6 : len i=6 <;> simp [l,p,p5,p6] <;> omega
  have t := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => row i)
  have e₁ := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => per₁ i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ] at t e₁
  rw [← pcard] at selected
  omega

#print axioms thirty_from_local
end SparseHexC8
