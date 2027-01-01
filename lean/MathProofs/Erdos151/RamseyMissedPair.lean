import MathProofs.Erdos151.RamseySevenCenters

/-! If the missed vertex is a double, the two blocks have sizes
three and four. Its two marks straddle both partitions. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x a b : Point}

structure MissedPair (A : SimpleGraph Point) (L : Point → Label) (x a b : Point) : Prop where
  data : FourDoubles A L
  two : (L x).card = 2
  miss : ¬ (neighborsIn A (triples L) x).Nonempty
  first : Center A L a
  second : Center A L b
  three : (block L (L a)).card = 3
  four : (block L (L b)).card = 4
  sep : Disjoint (block L (L a)) (block L (L b))
  cover : ∀ z ≠ x, OnSide (L z) (L a) ∨ OnSide (L z) (L b)
  across : ¬ (OnSide (L x) (L a) ∨ OnSide (L x) (L b))

set_option synthInstance.maxSize 2048 in
theorem FourDoubles.missed_pair {X : Point → Finset Point}
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (p : FourDoubles A L) (no : NoPair A L) (floor : 40 ≤ ∑ z, (L z).card)
    (two : (L x).card = 2) (miss : ¬ (neighborsIn A (triples L) x).Nonempty) :
    ∃ u v, MissedPair A L x u v := by
  obtain ⟨u,v,c,f,diff,cover⟩ := p.center_cover no floor two.ge miss
  have k := mem_triple.mp c.mem
  have j := mem_triple.mp f.mem
  have sep := block_disjoint diff
  have full : block L (L u) ∪ block L (L v) = triples L := by
    refine Subset.antisymm (union_subset (block_sub k) (block_sub j)) ?_
    intro z i
    have ne : z ≠ x := by rintro rfl; have := mem_triple.mp i; omega
    exact mem_union.mpr ((cover z ne).imp (on_block k i) (on_block j i))
  have across : ¬ (OnSide (L x) (L u) ∨ OnSide (L x) (L v)) := by
    intro side
    apply seven_cover ok p.size c.mem f.mem diff full
    intro z
    by_cases e : z = x
    · rwa [e]
    exact cover z e
  have sum := card_union_of_disjoint sep
  rw [full,p.size] at sum
  have := c.deg
  have := f.deg
  have := block_degree p.rows c.mem
  have := block_degree p.rows f.mem
  by_cases small : (block L (L u)).card = 3
  · exact ⟨u,v,p,two,miss,c,f,small,by omega,sep,cover,across⟩
  exact ⟨v,u,p,two,miss,f,c,by omega,by omega,sep.symm,
    fun z ne => (cover z ne).symm,fun h => across h.symm⟩

end Erdos151.MarkSums.TripleBlocks
