import MathProofs.Erdos151.RamseyOppositeSingles

/-! If four triples lie in a single block, each double crossing
its partition meets the fifth triple and no other. These doubles
are independent. This saves at least one incidence. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}
open HighSix

def crossing (L : Point → Label) (K : Label) :=
  (twice L).filter fun x => ¬ OnSide (L x) K

theorem isolated (p : Five A L) (k : K.card = 3) (four : (block L K).card = 4) :
    ∃ z ∈ triples L, z ∉ block L K ∧ crossing L K ⊆ singles A L ∧
      crossing L K ⊆ neighborsIn A univ z ∧ (∀ x ∉ insert z (crossing L K), OnSide (L x) K) ∧
      (∑ x, (L x).card) ≤ 39 + 2*(crossing L K).card := by
  have one : (triples L \ block L K).card = 1 := by
    rw [card_sdiff_of_subset (block_sub k),p.size,four]
  obtain ⟨z,eq⟩ := card_eq_one.mp one
  have t : z ∈ triples L := (mem_sdiff.mp (eq.symm.subset (mem_singleton_self _))).1
  let C := crossing L K
  have nb (x) (i : x ∈ C) : neighborsIn A (triples L) x = {z} := by
    obtain ⟨d,out⟩ := mem_filter.mp i
    apply eq_of_subset_of_card_le
    · intro y m
      obtain ⟨u,e⟩ := mem_neighbors.mp m
      exact eq.subset (mem_sdiff.mpr ⟨u,fun j => out (side_opposite p.rows e j)⟩)
    rw [card_singleton]
    exact card_pos.mpr (p.hit x (mem_two.mp d))
  have sub : C ⊆ singles A L := by
    intro x i
    exact mem_filter.mpr ⟨(mem_filter.mp i).1,by rw [nb x i,card_singleton]⟩
  have inc : C ⊆ neighborsIn A univ z := by
    intro x i
    exact mem_neighbors.mpr ⟨mem_univ _,
      (mem_neighbors.mp ((nb x i).symm.subset (mem_singleton_self _))).2.symm⟩
  have sides (x) (i : x ∉ insert z C) : OnSide (L x) K := by
    by_cases small : (L x).card ≤ 1
    · exact side_small K small
    by_cases d : (L x).card = 2
    · by_contra n
      exact i (mem_insert_of_mem (mem_filter.mpr ⟨mem_two.mpr d,n⟩))
    have j : x ∈ triples L := mem_triple.mpr (by
      have := p.floor x
      have := p.rows.degree x
      omega)
    apply side_of_block
    by_contra out
    exact i (mem_insert.mpr (.inl (mem_singleton.mp (eq.subset (mem_sdiff.mpr ⟨j,out⟩)))))
  have out : z ∉ C := fun i => by
    have := mem_two.mp (mem_filter.mp i).1
    have := mem_triple.mp t
    omega
  have limit := one_partition p.rows k _ sides
  rw [sum_insert out,mem_triple.mp t,sum_congr (s₁ := C) rfl
    (fun _ i => mem_two.mp (mem_filter.mp i).1),sum_const,smul_eq_mul] at limit
  exact ⟨z,t,(mem_sdiff.mp (eq.symm.subset (mem_singleton_self _))).2,sub,inc,sides,by omega⟩

theorem four_block (p : Five A L) (k : K.card = 3) (four : (block L K).card = 4) :
    (∑ z, (L z).card) ≤ 43 ∧ ((sixes A).card = 5 → (∑ z, (L z).card) ≤ 41) := by
  obtain ⟨z,_,_,sub,inc,_,limit⟩ := p.isolated k four
  obtain ⟨few,six⟩ := p.few_independent sub
    ((neighbors_independent p.rows.thin.tf (mem_univ z)).subset inc)
  constructor <;> omega

end Erdos151.MarkSums.WalkDeficit.Five
