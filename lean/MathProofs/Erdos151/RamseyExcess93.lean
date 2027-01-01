import MathProofs.Erdos151.RamseyExcess93Rows

/-! Above 44 incidences two partitions cannot cover the six
triples. Each populated block must then be a single edge. The
two doubles force four rows of length at most seven. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Excess93
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem matching (p : Data A L) (many : 45 ≤ ∑ x, (L x).card)
    (x : Point) (i : x ∈ triples L) : (neighborsIn A (triples L) x).card = 1 := by
  have missed (a b) (u : a ∈ triples L) (v : b ∈ triples L) :
      ¬ triples L ⊆ block L (L a) ∪ block L (L b) := by
    intro inc
    have eq := Subset.antisymm (union_subset (block_sub (L := L) (mem_triple.mp u))
      (block_sub (mem_triple.mp v))) inc
    have := (side_cover p.rows eq p.hit).bound p.rows (mem_triple.mp u) (mem_triple.mp v)
    omega
  obtain ⟨y,j,no⟩ := not_subset.mp (missed x x i i)
  have out : y ∉ block L (L x) := fun t => no (mem_union_left _ t)
  obtain ⟨z,k,away⟩ := not_subset.mp (missed x y i j)
  have sep := disjoint_union_left.mpr
    ⟨block_disjoint (fun t => away (mem_union_left _ t) : z ∉ block L (L x)),
     block_disjoint (fun t => away (mem_union_right _ t) : z ∉ block L (L y))⟩
  have sub := union_subset (block_sub (L := L) (mem_triple.mp i)) (block_sub (mem_triple.mp j))
  have total := card_le_card (union_subset sub (block_sub (mem_triple.mp k)))
  rw [card_union_of_disjoint sep,card_union_of_disjoint (block_disjoint out),p.size] at total
  have low (a) (m : a ∈ triples L) := card_pos.mpr (p.hit a (by rw [mem_triple.mp m]; decide))
  have := low x i
  have := low y j
  have := low z k
  have := block_degree p.rows i
  have := block_degree p.rows j
  have := block_degree p.rows k
  omega

private theorem row_bound (h : Rows A L) {D F : Label} (two : F.card = 2)
    (sep : Disjoint D F)
    (avoid : ∀ z, 2 ≤ (L z).card → Disjoint (L z) D ∨ Disjoint (L z) F)
    {a : Fin 6} (i : a ∈ D) : (row L a).card ≤ 7 := by
  have sub : (row L a).biUnion L ⊆ other F := by
    intro b m
    obtain ⟨z,j,u⟩ := mem_biUnion.mp m
    have v : a ∈ L z := (mem_filter.mp j).2
    apply mem_other.mpr
    by_cases small : (L z).card ≤ 1
    · rw [card_le_one_iff.mp small u v]
      exact disjoint_left.mp sep i
    have out := (avoid z (by omega)).resolve_left (fun e => disjoint_left.mp e v i)
    exact disjoint_left.mp out u
  have cap := card_le_card sub
  rw [other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,two] at cap
  have := h.marks _ (h.row_ind a)
  omega

set_option maxHeartbeats 800000 in
theorem bound (h : Rows A L) (m : mass A univ = 258)
    (excess : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 74) :
    (∑ x, (L x).card) ≤ 44 := by
  by_contra! many
  have p := data h m excess
  have cap := sum_le_sum (s := univ) fun a _ => h.private_cap a
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← Frozen.private_total] at cap
  have := double_count L
  obtain ⟨d,u,f,v,ne⟩ := one_lt_card.mp (show 1 < (twice L).card by omega)
  have left : (L d).card = 2 := (mem_filter.mp u).2
  have right : (L f).card = 2 := (mem_filter.mp v).2
  have touch (x) (i : x ∈ triples L) :=
    p.leaf ne left right i (matching p (by omega) x i)
  have sep : Disjoint (L d) (L f) := by
    obtain ⟨x,i⟩ := card_pos.mp (show 0 < (triples L).card by rw [p.size]; decide)
    obtain ⟨y,j⟩ := p.hit x (by rw [mem_triple.mp i]; decide)
    obtain ⟨k,e⟩ := mem_neighbors.mp j
    rcases touch x i with l|l <;> rcases touch y k with r|r
    · exact (h.thin.tf (mem_univ x) (mem_univ y) (mem_univ d) e l r).elim
    · exact opposite_doubles h i k e l r
    · exact opposite_doubles h k i e.symm r l
    exact (h.thin.tf (mem_univ x) (mem_univ y) (mem_univ f) e l r).elim
  have avoid (z) (big : 2 ≤ (L z).card) : Disjoint (L z) (L d) ∨ Disjoint (L z) (L f) := by
    obtain ⟨x,i⟩ := p.hit z big
    obtain ⟨j,e⟩ := mem_neighbors.mp i
    obtain ⟨y,k⟩ := p.hit x (by rw [mem_triple.mp j]; decide)
    obtain ⟨t,xy⟩ := mem_neighbors.mp k
    exact (touch y t).imp (opposite_doubles h j t xy e.symm)
      (opposite_doubles h j t xy e.symm)
  have each (a : Fin 6) (_ : a ∈ univ) :
      (row L a).card + (if a ∈ L d ∪ L f then 1 else 0) ≤ 8 := by
    split
    · rename_i i
      rcases mem_union.mp i with l|r
      · have := row_bound h right sep avoid l
        omega
      have := row_bound h left sep.symm (fun z b => (avoid z b).symm) r
      omega
    exact h.thin.cap _ (subset_univ _) (h.row_ind a)
  have total := sum_le_sum each
  rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,univ_inter,
    card_union_of_disjoint sep,left,right,sum_rows,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin] at total
  omega

end Erdos151.MarkSums.Excess93
