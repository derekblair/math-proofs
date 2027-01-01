import MathProofs.Erdos151.RamseyCutMissTripleTwo
import MathProofs.Erdos151.RamseySevenSideCover

/-! The two center partitions cover all labels except the missed
triple. Each mark of the common double label occurs at most seven
times. Both centers and both doubles occur in each row. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks.CutMissTriple
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

set_option synthInstance.maxSize 2048 in
theorem no_cover_of_layer {X : Point → Finset Point}
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (p : Seven127 A L) (floor : 40 ≤ ∑ z, (L z).card) : NoCover L := by
  intro a i b j cover
  have k := mem_triple.mp i
  have l := mem_triple.mp j
  have out : b ∉ block L (L a) := by
    intro m
    have one (z) (_ : z ∈ (univ : Finset Point)) : OnSide (L z) (L a) := by
      rcases cover z with u|u
      · exact u
      rcases mem_block.mp m with eq|eq
      · rwa [eq] at u
      rw [eq] at u
      simpa only [other_other] using u.flip
    have := side_sum_le p.rows k univ one
    omega
  have sub := union_subset (block_sub (L := L) k) (block_sub l)
  have full := Subset.antisymm sub (fun z m =>
    mem_union.mpr ((cover z).imp (on_block k m) (on_block l m)))
  exact seven_cover ok p.size i j out full cover

set_option maxHeartbeats 800000 in
theorem Two.shared_rows (q : Two A L x) :
    ∃ r s : Fin 6, r ≠ s ∧ (row L r).card ≤ 7 ∧ (row L s).card ≤ 7 ∧
      4 ≤ (row L r ∩ row L s).card ∧ twice L ⊆ row L r ∪ row L s := by
  have p := q.data
  obtain ⟨a,b,c,f,diff,left,right,cover⟩ := q.paths
  have same := q.center_inter c f diff left right
  obtain ⟨d,m⟩ := card_pos.mp (show 0 < (twice L).card by rw [q.two] <;> decide)
  have two : (L d).card = 2 := (mem_filter.mp m).2
  have pair : (L a ∩ L b).card = 2 := by rw [← same d m,two]
  have sep := p.rows.apart _ _ (q.hit m)
  let S := insert b (insert a (twice L))
  have place (z) (j : z ∈ L d) : (row L z).card ≤ 7 ∧ S ⊆ row L z := by
    have both := (same d m).subset j
    have sub : row L z ⊆ (univ \ {x}).filter fun w => z ∈ L w := by
      intro w t
      have h : z ∈ L w := (mem_filter.mp t).2
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,h⟩
      intro e
      rw [mem_singleton.mp e] at h
      exact disjoint_left.mp sep h j
    have bound := cell_row_on (S := univ \ {x}) p.rows (mem_triple.mp c.mem)
      (mem_triple.mp f.mem) (fun w t => cover w (fun e => (mem_sdiff.mp t).2 (mem_singleton.mpr e)))
      z both
    have := card_le_card sub
    refine ⟨by omega,?_⟩
    intro w t
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp t with e|t
    · rw [e]; exact (mem_inter.mp both).2
    rcases mem_insert.mp t with e|t
    · rw [e]; exact (mem_inter.mp both).1
    rw [same w t]
    exact both
  have absent (z) (j : z ∈ triples L) : z ∉ twice L := by
    intro h
    have : (L z).card = 2 := (mem_filter.mp h).2
    have := mem_triple.mp j
    omega
  have count : S.card = 4 := by
    have ne : b ≠ a := fun e => diff (by rw [e]; exact self_block _ _)
    have hb : b ∉ insert a (twice L) := fun h => absent b f.mem ((mem_insert.mp h).resolve_left ne)
    unfold S
    rw [card_insert_of_notMem hb,card_insert_of_notMem (absent a c.mem),q.two]
  obtain ⟨r,j,s,k,ne⟩ := one_lt_card.mp (show 1 < (L d).card by omega)
  obtain ⟨l,first⟩ := place r j
  obtain ⟨h,second⟩ := place s k
  have sub : S ⊆ row L r ∩ row L s := fun _ t => mem_inter.mpr ⟨first t,second t⟩
  refine ⟨r,s,ne,l,h,count.ge.trans (card_le_card sub),?_⟩
  intro v u
  exact mem_union_left _ (first (mem_insert_of_mem (mem_insert_of_mem u)))

end Erdos151.MarkSums.TripleBlocks.CutMissTriple
