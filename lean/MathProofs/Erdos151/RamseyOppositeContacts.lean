import MathProofs.Erdos151.RamseyOppositeCrossing

/-! An independent pair of single-contact doubles spends the
entire budget. Every further single-contact double meets both. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}
open HighSix HighSix.Full

theorem see_pair (p : Five A L) {C : Finset Point} (sub : C ⊆ singles A L)
    (ind : Independent A C) (two : C.card = 2)
    {d : Point} (i : d ∈ singles A L) (out : d ∉ C) : C ⊆ neighborsIn A univ d := by
  have dis : Disjoint {d} C := disjoint_singleton_left.mpr out
  have price := p.single_subset (union_subset (singleton_subset_iff.mpr i) sub)
  have zero : mass A C = 0 := links_independent ind
  rw [card_union_of_disjoint dis,card_singleton,two,links_join dis,zero,links,sum_singleton] at price
  have cap := LowPairs.mass_bound p.rows.thin.tf {d}
  rw [card_singleton] at cap
  have := (p.few_independent sub ind).2 two
  have eq := eq_of_subset_of_card_le
    (show neighborsIn A C d ⊆ C from filter_subset _ _) (by omega)
  exact eq.symm.subset.trans (filter_subset_filter _ (subset_univ C))

theorem crossing_singles (p : Five A L) (k : K.card = 3) (four : (block L K).card = 4)
    (cover : block L K ∪ block L J = triples L) (high : 42 ≤ ∑ x, (L x).card) :
    (crossing L K).card = 2 ∧ singles A L ⊆ crossing L K ∪ (fit L K ∩ fit L J) := by
  obtain ⟨z,t,out,sub,inc,side,limit⟩ := p.isolated k four
  have ind := (neighbors_independent p.rows.thin.tf (mem_univ z)).subset inc
  have two : (crossing L K).card = 2 := le_antisymm (p.few_independent sub ind).1 (by omega)
  have marks := p.crossing_marks k t inc side high
  have b : z ∈ block L J := (mem_union.mp (cover.symm.subset t)).resolve_left out
  refine ⟨two,?_⟩
  intro d i
  by_cases m : d ∈ crossing L K
  · exact mem_union_left _ m
  have seen := p.see_pair sub ind two i m
  have inside : L d ⊆ L z := by
    intro a j
    by_contra n
    obtain ⟨x,l,r⟩ := mem_biUnion.mp (marks.symm.subset (mem_other.mpr n))
    exact disjoint_left.mp (p.rows.apart _ _ (mem_neighbors.mp (seen l)).2) j r
  have u := (mem_filter.mp i).1
  have left : OnSide (L d) K := by
    by_contra bad
    exact m (mem_filter.mpr ⟨u,bad⟩)
  have right : OnSide (L d) J := (side_of_block b).imp
    (fun j => inside.trans j) (fun j => inside.trans j)
  exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨u,left⟩,mem_filter.mpr ⟨u,right⟩⟩)

theorem path_doubles (p : Five A L) (k : K.card = 3) (four : (block L K).card = 4)
    (cover : block L K ∪ block L J = triples L) (high : 42 ≤ ∑ x, (L x).card) :
    (twice L).card ≤ 4 + (fit L K ∩ fit L J).card := by
  obtain ⟨two,sub⟩ := p.crossing_singles k four cover high
  have inc : twice L ⊆ (crossing L K ∪ (fit L K ∩ fit L J)) ∪ extra A L K := by
    intro d i
    by_cases side : OnSide (L d) K
    · by_cases j : d ∈ fit L J
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨i,side⟩,j⟩))
      by_cases n : (neighborsIn A (triples L) d).card = 1
      · exact mem_union_left _ (sub (mem_filter.mpr ⟨i,n⟩))
      have := card_pos.mpr (p.hit d (mem_two.mp i))
      exact mem_union_right _ (p.unique_side k cover i (by omega) j)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨i,side⟩))
  have := (card_le_card inc).trans (card_union_le _ _)
  have := card_union_le (crossing L K) (fit L K ∩ fit L J)
  have := (p.extra_cost k).1
  omega

theorem five_doubles (p : Five A L) (short : ShortPairs L)
    (high : 42 ≤ ∑ x, (L x).card) : (twice L).card ≤ 5 := by
  obtain ⟨U,V,g,sep⟩ := p.grid
  have few := p.overlap g short
  by_cases l : (block L U).card = 4
  · have := p.path_doubles g.k l g.cover high
    omega
  by_cases r : (block L V).card = 4
  · have rev : block L V ∪ block L U = triples L := by rw [union_comm,g.cover]
    have t := p.path_doubles g.j r rev high
    rw [inter_comm] at t
    omega
  have n := card_union_of_disjoint sep
  rw [g.cover,p.size] at n
  have a := p.extra_cost g.k
  have b := p.extra_cost g.j
  have c := p.single_limit
  have d := p.account_doubles g
  have := p.proper g.k
  have := p.proper g.j
  have left := a.2 (by omega)
  have right := b.2 (by omega)
  rcases p.six_mass with h|h <;> omega

end Erdos151.MarkSums.WalkDeficit.Five
