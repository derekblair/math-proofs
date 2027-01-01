import MathProofs.Erdos151.RamseyTripleCells

/-! A double meeting a triple lies on the opposite side of its
partition. One partition supports at most 36 incidences, plus two
per exceptional double. Two partitions support at most 44 if there
are no exceptions. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label} {x : Point}

theorem side_small (K : Label) {S : Label} (one : S.card ≤ 1) : OnSide S K := by
  unfold OnSide
  by_cases yes : S ⊆ K
  · exact .inl yes
  obtain ⟨a,m,out⟩ := not_subset.mp yes
  exact .inr fun b i => mem_other.mpr (by rw [card_le_one_iff.mp one i m]; exact out)

theorem side_opposite (h : Rows A L) {y : Point} (e : A.Adj x y)
    (i : y ∈ block L K) : OnSide (L x) K := by
  unfold OnSide
  have dis := disjoint_left.mp (h.apart _ _ e)
  rcases mem_block.mp i with l|r
  · exact .inr fun a m => mem_other.mpr fun n => dis m (by rw [l]; exact n)
  refine .inl fun a m => ?_
  by_contra n
  exact dis m (by rw [r,mem_other]; exact n)

theorem side_cover (h : Rows A L) (cover : block L K ∪ block L J = triples L)
    (hit : ∀ z, 2 ≤ (L z).card → (neighborsIn A (triples L) z).Nonempty) :
    SideCover L K J := by
  intro z
  by_cases one : (L z).card ≤ 1
  · exact .inl (side_small K one)
  obtain ⟨y,i⟩ := hit z (by omega)
  obtain ⟨m,e⟩ := mem_neighbors.mp i
  rw [← cover] at m
  exact (mem_union.mp m).imp (side_opposite h e) (side_opposite h e)

private theorem restricted_row (h : Rows A L) {S : Finset Point}
    (side : ∀ z ∈ S, OnSide (L z) K) (k : K.card = 3)
    (a : Fin 6) (i : a ∈ K) : (S.filter fun z => a ∈ L z).card ≤ 6 := by
  let R := S.filter fun z => a ∈ L z
  have sub : R ⊆ row L a := filter_subset_filter _ (subset_univ S)
  have labels : R.biUnion L ⊆ K := by
    intro b j
    obtain ⟨z,m,n⟩ := mem_biUnion.mp j
    obtain ⟨s,t⟩ := mem_filter.mp m
    exact (Or.resolve_right (side z s) fun u => mem_other.mp (u t) i) n
  have := h.marks R ((h.row_ind a).subset sub)
  have := card_le_card labels
  change R.card ≤ 6
  omega

theorem side_sum_le (h : Rows A L) (k : K.card = 3) (S : Finset Point)
    (ok : ∀ z ∈ S, OnSide (L z) K) : (∑ z ∈ S, (L z).card) ≤ 36 := by
  have each (a : Fin 6) (_ : a ∈ univ) : (S.filter fun z => a ∈ L z).card ≤ 6 := by
    by_cases i : a ∈ K
    · exact restricted_row h ok k a i
    exact restricted_row (S := S) h (fun z m => (ok z m).flip)
      (other_three k) a (mem_other.mpr i)
  have total := sum_le_sum each
  have eq : (∑ a, (S.filter fun z => a ∈ L z).card) = ∑ z ∈ S, (L z).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp
  rw [eq,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  exact total

theorem one_partition (h : Rows A L) (k : K.card = 3) (D : Finset Point)
    (side : ∀ z ∉ D, OnSide (L z) K) :
    (∑ z, (L z).card) ≤ 36 + ∑ z ∈ D, (L z).card := by
  have total := side_sum_le h k (univ \ D) (fun z i => side z (mem_sdiff.mp i).2)
  rw [← sum_sdiff (f := fun z => (L z).card) (subset_univ D)]
  omega

end Erdos151.MarkSums.TripleBlocks
