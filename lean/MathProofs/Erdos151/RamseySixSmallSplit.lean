import MathProofs.Erdos151.RamseySixSmallMatching

/-! A block of three accounts for at most two edges. The remaining
triples have an edge. If that edge formed a block by itself, the
sixth triple would be isolated. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

namespace Profile

theorem small_split (p : HighSix.Profile A L)
    (small : ∀ x ∈ triples L, (block L (L x)).card ≤ 3) :
    ∃ x ∈ triples L, ∃ y ∈ triples L, y ∉ block L (L x) ∧
      (block L (L x)).card = 3 ∧ (block L (L y)).card = 3 := by
  obtain ⟨x,i,high⟩ := p.three_block
  have size : (block L (L x)).card = 3 := Nat.le_antisymm (small x i) high
  have k := mem_triple.mp i
  let R := triples L \ block L (L x)
  have cut : mass A (triples L) = mass A (block L (L x)) + mass A R :=
    block_split p.rows k _ (Subset.refl _) (block_sub k)
  have cap := LowPairs.mass_bound p.rows.thin.tf (block L (L x))
  rw [size] at cap
  have edge : ∃ y ∈ R, ∃ z ∈ R, A.Adj y z := by
    by_contra no
    have ind : Independent A R := by
      intro y z j u e
      exact no ⟨y,j,z,u,e⟩
    have zero : mass A R = 0 := links_independent ind
    have := p.costs.2
    omega
  obtain ⟨y,u,z,v,e⟩ := edge
  obtain ⟨j,out⟩ := mem_sdiff.mp u
  have m := (mem_sdiff.mp v).1
  refine ⟨x,i,?_⟩
  by_contra no
  have one {a b} (aR : a ∈ R) (bT : b ∈ triples L) (adj : A.Adj a b) :
      (neighborsIn A (triples L) a).card = 1 := by
    obtain ⟨aT,away⟩ := mem_sdiff.mp aR
    have pos := card_pos.mpr (show (neighborsIn A (triples L) a).Nonempty from
      ⟨b,mem_neighbors.mpr ⟨bT,adj⟩⟩)
    have := block_degree p.rows aT
    have := small a aT
    by_contra ne
    exact no ⟨a,aT,away,size,by omega⟩
  have left := one u m e
  have right := one v j e.symm
  have b : (block L (L y)).card = 2 := by
    have := block_degree p.rows j
    have := small y j
    by_contra ne
    exact no ⟨y,j,out,size,by omega⟩
  have sub := union_subset (block_sub (L := L) k) (block_sub (mem_triple.mp j))
  obtain ⟨w,n,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show (block L (L x) ∪ block L (L y)).card < (triples L).card by
      rw [card_union_of_disjoint (block_disjoint out),size,b,p.six]; decide)
  have dis := disjoint_union_left.mpr
    ⟨block_disjoint (show w ∉ block L (L x) from fun t => miss (mem_union_left _ t)),
     block_disjoint (show w ∉ block L (L y) from fun t => miss (mem_union_right _ t))⟩
  have bound := card_le_card (union_subset sub (block_sub (mem_triple.mp n)))
  rw [card_union_of_disjoint dis,card_union_of_disjoint (block_disjoint out),
    size,b,p.six] at bound
  have := block_degree p.rows n
  exact p.no_edge_isolate n j m e (by omega) left right

end Profile
end Erdos151.MarkSums.HighSix
