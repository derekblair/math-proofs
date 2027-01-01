import MathProofs.Erdos151.RamseyExcess93Rows

/-! If a seventh vertex supplies all the missing contacts of
the six triples, it must meet at least four of them. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Excess93
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {u : Point}

private theorem block_price (p : Data A L) (out : u ∉ triples L)
    (two : ∀ y ∈ triples L, 2 ≤ (neighborsIn A ({u} ∪ triples L) y).card)
    (x : Point) (i : x ∈ triples L) :
    3 ≤ (block L (L x)).card ∧
      ((block L (L x)).card ≤ 3 → 2 ≤ links A {u} (block L (L x))) := by
  let B := block L (L x)
  have sub : B ⊆ triples L := block_sub (mem_triple.mp i)
  have dis : Disjoint ({u} : Finset Point) B := disjoint_singleton_left.mpr fun j => out (sub j)
  have each (y) (j : y ∈ B) : 2 ≤ (neighborsIn A ({u} ∪ B) y).card := by
    refine (two y (sub j)).trans (card_le_card ?_)
    intro z m
    obtain ⟨k,e⟩ := mem_neighbors.mp m
    refine mem_neighbors.mpr ⟨?_,e⟩
    rcases mem_union.mp k with t|t
    · exact mem_union_left _ t
    have eq := mem_cls.mp (opposite_class p.rows (mem_triple.mp (sub j))
      (x := y) (mem_cls.mpr rfl) (mem_neighbors.mpr ⟨t,e⟩))
    apply mem_union_right
    apply mem_block.mpr
    rcases mem_block.mp j with a|a
    · exact .inr (by rw [eq,a])
    exact .inl (by rw [eq,a,other_other])
  have need := sum_le_sum each
  rw [sum_const,smul_eq_mul] at need
  change B.card * 2 ≤ links A B ({u} ∪ B) at need
  rw [links_split dis,links_self,links_flip A B] at need
  have little := LowPairs.mass_bound p.rows.thin.tf B
  have big := LowPairs.mass_bound p.rows.thin.tf ({u} ∪ B)
  rw [links_join dis,card_union_of_disjoint dis,card_singleton] at big
  have := block_degree p.rows i
  have := card_pos.mpr (p.hit x (by rw [mem_triple.mp i]; decide))
  have lo : 2 ≤ B.card := by unfold B; omega
  change 3 ≤ B.card ∧ (B.card ≤ 3 → 2 ≤ links A {u} B)
  have three : 3 ≤ B.card := by
    by_contra! small
    rw [show B.card = 2 by omega] at need little big
    omega
  refine ⟨three,fun upper => ?_⟩
  rw [show B.card = 3 by omega] at need little
  omega

theorem Data.four (p : Data A L) (floor : 40 ≤ ∑ x, (L x).card)
    (out : u ∉ triples L)
    (two : ∀ y ∈ triples L, 2 ≤ (neighborsIn A ({u} ∪ triples L) y).card) :
    4 ≤ links A {u} (triples L) := by
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < (triples L).card by rw [p.size]; decide)
  have k := mem_triple.mp i
  have missed : ¬ triples L ⊆ block L (L x) := by
    intro inc
    have full : block L (L x) ∪ block L (L x) = triples L := by
      rw [union_idempotent]
      exact Subset.antisymm (block_sub k) inc
    have side := side_cover p.rows full p.hit
    have := side_sum_le p.rows k univ (fun z _ => (side z).elim id id)
    omega
  obtain ⟨y,j,away⟩ := not_subset.mp missed
  have dis := block_disjoint away
  have sub := union_subset (block_sub (L := L) k) (block_sub (mem_triple.mp j))
  have size := card_le_card sub
  rw [card_union_of_disjoint dis,p.size] at size
  obtain ⟨a,left⟩ := block_price p out two x i
  obtain ⟨b,right⟩ := block_price p out two y j
  have cost := links_mono (G := A) (U := {u}) sub
  rw [links_flip,links_split dis,links_flip A _ {u}] at cost
  have := left (by omega)
  have := right (by omega)
  omega

end Erdos151.MarkSums.Excess93
