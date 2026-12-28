import MathProofs.DyadicRank.MomentTraceVC

/-! At the points in one nonempty support the projection has
a constant, nonzero value. One selected coordinate is therefore
determined by the others on all of those points at once. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Finset Matrix Sparse
variable {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]

theorem recover_one (R : I → Finset V) (o : Order I) (i : I) (hi : (R i).Nonempty) :
    ∃ j : (plan R o).ids, ∀ x ∈ R i, ∀ y ∈ R i,
      (∀ k : (plan R o).ids, k ≠ j → (x ∈ R k.val ↔ y ∈ R k.val)) →
      ∀ k : (plan R o).ids, x ∈ R k.val ↔ y ∈ R k.val := by
  let u := (plan R o).ids
  let term (z : V) (k : u) := table R u i k * binary R k.val z
  have value (z : V) (hz : z ∈ R i) : (∑ k : u, term z k) = (gram R u).det := by
    have he : table R u * Pivot.rows (binary R) u = (gram R u).det • binary R :=
      (Sparse.factor R o).2.2
    calc
      _ = (table R u * Pivot.rows (binary R) u) i z := by rw [Matrix.mul_apply] <;> rfl
      _ = _ := by rw [he,Matrix.smul_apply,smul_eq_mul]; simp only [binary,of_apply,ite_eq_left hz,mul_one]
  have hex : ∃ k : u, table R u i k ≠ 0 := by
    obtain ⟨z,hz⟩ := hi
    by_contra h
    apply plan_det R o
    change (gram R u).det = 0
    rw [← value z hz]
    refine sum_eq_zero fun k _ => ?_
    have hk : table R u i k = 0 := by
      by_contra e
      exact h ⟨k,e⟩
    simp only [term,hk,zero_mul]
  obtain ⟨j,hj⟩ := hex
  refine ⟨j,?_⟩
  intro x hx y hy he k
  by_cases hk : k = j
  · subst k
    have hz : (∑ a : u, (term x a - term y a)) = 0 := by
      rw [sum_sub_distrib,value x hx,value y hy,sub_self]
    have ht (a : u) (_ : a ∈ univ) (ha : a ≠ j) : term x a - term y a = 0 := by
      simp only [term,binary,of_apply,he a ha,sub_self]
    rw [sum_eq_single_of_mem j (mem_univ _) ht] at hz
    have hm : binary R j.val x = binary R j.val y := mul_left_cancel₀ hj (sub_eq_zero.mp hz)
    by_cases ha : x ∈ R j.val <;> by_cases hb : y ∈ R j.val <;>
      simp [binary,ha,hb] at hm ⊢
  · exact he k hk

end DyadicRank.MomentDensity
