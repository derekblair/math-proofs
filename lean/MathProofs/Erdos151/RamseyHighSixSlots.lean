import MathProofs.Erdos151.RamseyHighSixDoubleSplit

/-! The separated pair of rows and its complement have only 38 places. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Full
theorem large_block (p : Full A L) (singles : (once L).card = 14) :
    ∃ x ∈ triples L, 4 ≤ (block L (L x)).card := by
  by_contra! no
  have small (x) (i : x ∈ triples L) : (block L (L x)).card ≤ 3 := Nat.le_of_lt_succ (no x i)
  obtain ⟨x,i,three⟩ := popular p.toProfile (p.small_mass small)
  let K := L x
  let T := neighborsIn A (triples L) x
  have two : K.card = 2 := mem_two.mp i
  have four : (other K).card = 4 := by
    rw [other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,two]
  have all : fit L K = twice L := by
    refine Subset.antisymm (filter_subset _ _) ?_
    exact fun _ j => mem_filter.mpr ⟨j,p.double_split small i three j⟩
  have count := pool_split L K
  rw [all,p.eight] at count
  have pair (J : Label) (z) (m : z ∈ pool L J) : (L z).card = 2 := mem_two.mp (mem_filter.mp m).1
  have first := inside_slots (S := pool L K) (K := K) p.rows (fun _ m => (mem_filter.mp m).2)
    (fun z m => (pair _ z m).ge)
  rw [sum_congr (s₁ := pool L K) rfl (pair K),sum_const,smul_eq_mul,two] at first
  have tri (z) (m : z ∈ T) : (L z).card = 3 := mem_triple.mp (mem_neighbors.mp m).1
  have sep : Disjoint T (pool L (other K)) := by
    apply disjoint_left.mpr
    intro z a b
    have := pair _ z b
    have := tri z a
    omega
  have entry (z) (m : z ∈ T ∪ pool L (other K)) : L z ⊆ other K ∧ 2 ≤ (L z).card := by
    rcases mem_union.mp m with u|u
    · exact ⟨near_triple p.rows (mem_neighbors.mp u).2,by rw [tri z u]; decide⟩
    exact ⟨(mem_filter.mp u).2,(pair _ z u).ge⟩
  have last := inside_slots (S := T ∪ pool L (other K)) (K := other K) p.rows
    (fun z m => (entry z m).1) (fun z m => (entry z m).2)
  rw [sum_union sep,sum_congr (s₁ := T) rfl tri,
    sum_congr (s₁ := pool L (other K)) rfl (pair (other K)),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,four] at last
  have := private_split L K
  change 3 ≤ T.card at three
  omega

end Full

end Erdos151.MarkSums.HighSix
