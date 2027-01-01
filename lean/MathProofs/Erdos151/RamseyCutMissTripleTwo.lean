import MathProofs.Erdos151.RamseyCutMissTriplePayer
import MathProofs.Erdos151.RamseyMarkSlots

/-! The two doubles fit in both centers and so carry the same
pair of marks. Those marks have room for six private vertices.
The complementary four carry five triples, leaving room for
thirteen more private vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

theorem CutMissTriple.Two.center_inter {a b : Point} (q : CutMissTriple.Two A L x)
    (c : Center A L a) (f : Center A L b) (diff : b ∉ block L (L a))
    (left : (block L (L a)).card = 3) (right : (block L (L b)).card = 3)
    (v : Point) (j : v ∈ twice L) : L v = L a ∩ L b := by
  have pair (v) (j : v ∈ twice L) : (L v).card = 2 := (mem_filter.mp j).2
  have fit := q.path_pay c left
  have fd := q.path_pay f right
  have cap : (L a ∩ L b).card ≤ 2 := by
    by_contra! many
    have ab : L a ∩ L b = L a := eq_of_subset_of_card_le inter_subset_left
      (by have := mem_triple.mp c.mem; omega)
    have ba : L a ∩ L b = L b := eq_of_subset_of_card_le inter_subset_right
      (by have := mem_triple.mp f.mem; omega)
    exact diff (mem_block.mpr (.inl (ba.symm.trans ab)))
  exact eq_of_subset_of_card_le (fun _ u => mem_inter.mpr ⟨fit v j u,fd v j u⟩)
    (by have := pair v j; omega)

set_option maxHeartbeats 800000 in
theorem Seven127.two_cut_private (p : Seven127 A L) (two : (twice L).card = 2)
    (high : 45 ≤ ∑ z, (L z).card) (i : x ∈ triples L)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) :
    (once L).card ≤ 19 := by
  have no_cover : CutMissTriple.NoCover L := by
    intro a j b k cover
    have := cover.bound p.rows (mem_triple.mp j) (mem_triple.mp k)
    omega
  have q : CutMissTriple.Two A L x := ⟨p,two,by omega,no_cover,i,miss⟩
  obtain ⟨a,b,c,f,diff,left,right,_⟩ := q.paths
  obtain ⟨d,m⟩ := card_pos.mp (show 0 < (twice L).card by omega)
  have pair (v) (j : v ∈ twice L) : (L v).card = 2 := (mem_filter.mp j).2
  have fit := q.path_pay c left
  have fd := q.path_pay f right
  have same := q.center_inter c f diff left right
  have first := inside_slots (K := L d) (S := twice L) p.rows
    (fun v j => ((same v j).trans (same d m).symm).subset) (fun v j => (pair v j).ge)
  rw [sum_congr rfl pair,sum_const,smul_eq_mul,two,pair d m] at first
  let F := neighborsIn A (triples L) a
  let G := neighborsIn A (triples L) b
  let S := insert x (F ∪ G)
  have opp {v : Point} (t : Center A L v) :
      neighborsIn A (triples L) v ⊆ cls L (other (L v)) :=
    opposite_class p.rows (mem_triple.mp t.mem) (x := v) (mem_cls.mpr rfl)
  have dis : Disjoint F G := disjoint_left.mpr fun _ u v =>
    disjoint_left.mp (block_disjoint diff) (mem_union_right _ (opp c u))
      (mem_union_right _ (opp f v))
  have out : x ∉ F ∪ G := by
    intro j
    rcases mem_union.mp j with h|h
    · exact q.apart c.mem (mem_neighbors.mp h).2.symm
    exact q.apart f.mem (mem_neighbors.mp h).2.symm
  have size : 5 ≤ S.card := by
    have first : 2 ≤ F.card := c.deg
    have last : 2 ≤ G.card := f.deg
    unfold S
    rw [card_insert_of_notMem out,card_union_of_disjoint dis]
    omega
  have sub : S ⊆ triples L :=
    insert_subset i (union_subset (filter_subset _ _) (filter_subset _ _))
  have small (y) (j : y ∈ S) : (L y).card = 3 := mem_triple.mp (sub j)
  have inside (y) (j : y ∈ S) : L y ⊆ other (L d) := by
    rcases mem_insert.mp j with e|u
    · rw [e]; exact near_triple p.rows (q.hit m).symm
    rcases mem_union.mp u with h|h
    · rw [mem_cls.mp (opp c h)]
      exact fun _ v => mem_other.mpr fun w => mem_other.mp v (fit d m w)
    rw [mem_cls.mp (opp f h)]
    exact fun _ v => mem_other.mpr fun w => mem_other.mp v (fd d m w)
  have four : (other (L d)).card = 4 := by
    rw [other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,pair d m]
  have limit := inside_slots p.rows inside (fun y j => by rw [small y j] <;> decide)
  rw [sum_congr rfl small,sum_const,smul_eq_mul,four] at limit
  have := private_split L (L d)
  omega

theorem Seven127.no_two_cut_missed_triple (p : Seven127 A L) (two : (twice L).card = 2)
    (high : 45 ≤ ∑ z, (L z).card) (i : x ∈ triples L)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) (priv : 20 ≤ (once L).card) :
    False := by
  have := p.two_cut_private two high i miss
  omega

end Erdos151.MarkSums.TripleBlocks
