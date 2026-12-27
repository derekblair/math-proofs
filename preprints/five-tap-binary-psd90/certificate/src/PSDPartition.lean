import Mathlib
open scoped BigOperators
open Finset
namespace StencilPSD

noncomputable def ind {T : Type*} [DecidableEq T] (i t : T) : ℝ := if i=t then 1 else 0

theorem ind_sum {T : Type*} [Fintype T] [DecidableEq T] (i : T) :
    ∑ t : T,ind i t=1 := by
  simp [ind]

theorem ind_pair {T : Type*} [Fintype T] [DecidableEq T] (i j : T) :
    ∑ t : T,ind i t*ind j t=ind i j := by
  by_cases hij : i=j
  · subst j
    simp [ind]
  · unfold ind
    simp [hij]

theorem indicator_local {T : Type*} [Fintype T] [DecidableEq T] (i j : T) :
    ∑ t : T, ∑ u : T,(ind i t-ind i u)*(ind j t-ind j u) =
      2*(Fintype.card T:ℝ)*ind i j-2 := by
  have he (t u : T) : (ind i t-ind i u)*(ind j t-ind j u)=
      ind i t*ind j t + ind i u*ind j u - ind i t*ind j u - ind i u*ind j t := by ring
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,←Finset.mul_sum,←Finset.sum_mul,ind_sum,ind_pair,mul_one,one_mul]
  rw [ind_sum]
  ring

theorem partition_bound {A T : Type*} [Fintype A] [Fintype T] [DecidableEq T]
    (Q : A→A→ℝ) (hQ : ∀ x : A→ℝ, 0 ≤ ∑ a : A, ∑ b : A,Q a b*x a*x b)
    (f : A→T) :
    (∑ a : A, ∑ b : A,Q a b) ≤
      (Fintype.card T:ℝ)*(∑ a : A, ∑ b : A,Q a b*ind (f a) (f b)) := by
  let H (t u : T) (a b : A) := Q a b*(ind (f a) t-ind (f a) u)*(ind (f b) t-ind (f b) u)
  have hn : 0 ≤ ∑ t : T, ∑ u : T, ∑ a : A, ∑ b : A,H t u a b := by
    apply sum_nonneg
    intro t _
    apply sum_nonneg
    intro u _
    exact hQ (fun a=>ind (f a) t-ind (f a) u)
  have he : (∑ t : T, ∑ u : T, ∑ a : A, ∑ b : A,H t u a b) =
      ∑ a : A, ∑ b : A, ∑ t : T, ∑ u : T,H t u a b := by
    calc
      _ = ∑ t : T, ∑ a : A, ∑ u : T, ∑ b : A,H t u a b := by
        apply sum_congr rfl; intro t _; exact sum_comm
      _ = ∑ a : A, ∑ t : T, ∑ u : T, ∑ b : A,H t u a b := sum_comm
      _ = ∑ a : A, ∑ t : T, ∑ b : A, ∑ u : T,H t u a b := by
        apply sum_congr rfl; intro a _
        apply sum_congr rfl; intro t _; exact sum_comm
      _ = _ := by apply sum_congr rfl; intro a _; exact sum_comm
  rw [he] at hn
  have hlocal (a b : A) : (∑ t : T,∑ u : T,H t u a b)=
      2*(Fintype.card T:ℝ)*(Q a b*ind (f a) (f b))-2*Q a b := by
    unfold H
    simp_rw [mul_assoc,←Finset.mul_sum,indicator_local]
    ring
  simp_rw [hlocal,Finset.sum_sub_distrib,←Finset.mul_sum] at hn
  linarith

end StencilPSD
#print axioms StencilPSD.partition_bound
