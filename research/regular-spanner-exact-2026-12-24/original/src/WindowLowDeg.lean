import WindowEUpper
import WindowPathSum
import MatchingRelationSubset
open Finset Classical
namespace ShapeReduction
theorem low_degree_sum_exists (n β w:ℕ) (hn:1≤n) (hβ:1≤β) (hw:w%2=0)
 (hbound:w≤2*n-2) (hsmall:β=1→w≤n):
 ∃ Q:Fin n→Fin n→Prop,(∀ x y,Q x y↔Q y x)∧(∀ x,¬Q x x)∧
 (∀ x,(univ.filter (Q x)).card≤β)∧(∑ x,(univ.filter (Q x)).card=w):=by
  classical
  by_cases he:β=1
  · obtain ⟨T,hT,hTc,Q,hQs,hQl,hQsupp,hQdeg⟩:=matching_relation_on_subset (univ:Finset (Fin n)) (w/2) (by rw [card_univ,Fintype.card_fin]; have :=hsmall he; omega)
    refine ⟨Q,hQs,hQl,?_,?_⟩
    · intro x
      rw [hQdeg]
      split_ifs <;> omega
    · simp_rw [hQdeg]
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,hTc]
      simp only [Nat.cast_id]
      omega
  · have hm:w/2<n:=by omega
    refine ⟨shortPath (w/2),?_,?_,?_,?_⟩
    · intro x y; simp [shortPath,or_comm]
    · intro x h; rcases h with h|h <;> omega
    · intro x
      exact le_trans (shortPath_degree_le hm x) (by omega)
    · rw [shortPath_degree_sum hm]; omega
#print axioms low_degree_sum_exists
end ShapeReduction
