import MathProofs.Erdos151.RamseyTripleCells
import MathProofs.Erdos151.RamseyTripleExterior
import MathProofs.Erdos151.RamseySixBlanks

/-! Two complementary blocks force twenty singleton labels and six
blanks. The blanks need twelve contacts to triples, but can afford ten. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem private_lower (p : Profile A L) (size : (triples L).card = 8)
    (both : ∀ x ∈ blank L, 2 ≤ (neighborsIn A (triples L) x).card) :
    20 ≤ (once L).card := by
  have each (x : Point) (_ : x ∈ univ) :
      2 ≤ (neighborsIn A (triples L) x).card + (if x ∈ once L then 1 else 0) := by
    by_cases z : (L x).card = 0
    · have := both x (mem_filter.mpr ⟨mem_univ _,z⟩)
      omega
    simp only [mem_once]
    split
    · have := p.one x
      omega
    have := p.two x (by omega)
    omega
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,← card_filter,
    filter_mem_eq_inter,univ_inter,incidence_flip,sum_congr rfl p.six,
    sum_const,smul_eq_mul,size] at total
  omega

private theorem private_upper (p : Profile A L) (size : (triples L).card = 8) :
    (once L).card + 24 ≤ ∑ x, (L x).card := by
  have each (x : Point) (_ : x ∈ univ) :
      (if x ∈ once L then 1 else 0) + 3*(if x ∈ triples L then 1 else 0) ≤ (L x).card := by
    simp only [mem_once,mem_triple]
    split_ifs <;> omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,size] at total
  exact total

theorem Profile.impossible (p : Profile A L) : False := by
  obtain ⟨K,J,k,j,dis,cover,size⟩ := p.blocks
  have u := p.within j cover
  have v := p.within k (K := J) (by rw [union_comm]; exact cover)
  have both (x) (i : x ∈ blank L) : 2 ≤ (neighborsIn A (triples L) x).card := by
    have a := p.blank_hit k u size i
    have b := p.blank_hit j v size i
    have sep : Disjoint (neighborsIn A (block L K) x) (neighborsIn A (block L J) x) :=
      (dis.mono_left (filter_subset _ _)).mono_right (filter_subset _ _)
    have sub : neighborsIn A (block L K) x ∪ neighborsIn A (block L J) x ⊆
        neighborsIn A (triples L) x := union_subset
      (filter_subset_filter _ (block_sub k.three)) (filter_subset_filter _ (block_sub j.three))
    have := card_le_card sub
    rw [card_union_of_disjoint sep] at this
    omega
  have s := cell_bound p k.three j.three cover u v
  have low := private_lower p size both
  have high := private_upper p size
  have count := count_triples p.small
  have six : (blank L).card = 6 := by omega
  have cap := six_blank_needs p.rows six low (triples L)
    (fun _ i => by rw [mem_triple.mp i] <;> decide)
  have need := sum_le_sum both
  rw [sum_const,smul_eq_mul,six] at need
  unfold links at cap
  omega

theorem not_extreme (h : Rows A L) :
    ¬ Extreme (mass A univ) (blank L).card (once L).card (∑ x, (L x).card) :=
  fun e => (profile h e).impossible

end Erdos151.MarkSums.TripleBlocks
