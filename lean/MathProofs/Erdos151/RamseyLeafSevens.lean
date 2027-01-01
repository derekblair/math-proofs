import MathProofs.Erdos151.RamseyLeafDegrees

/-! The sevens at x and c are disjoint. Every seven at c must
also see z, leaving no room for a neighbor of degree seven. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point}

variable {b c : Point}

theorem chain_sevens_disjoint (p : Five A L) (t : Chain A L x b c y z) :
    Disjoint (hitsR A x) (hitsR A c) := by
  obtain ⟨dx,_,dc,_,_⟩ := p.chain_degrees t
  have q := (p.need_six t).1
  obtain ⟨v,i,out,n,_⟩ := p.remaining_six q
  have away {w} (j : w ∈ triples L) (d : ns A w = nt A L w) : v ∈ dual A univ w := by
    refine mem_dual.mpr ⟨mem_univ _,fun eq => out (eq.symm ▸ j),fun e => ?_⟩
    have u : v ∈ neighborsIn A (sixes A \ triples L) w :=
      mem_neighbors.mpr ⟨mem_sdiff.mpr ⟨i,out⟩,e⟩
    have := card_pos.mpr (show (neighborsIn A (sixes A \ triples L) w).Nonempty from ⟨v,u⟩)
    have := p.more w
    omega
  have cap := (p.reach (p.sub t.tx) (p.sub t.tc) i t.xc
    (away t.tx (dx.trans t.dx.symm)) (away t.tc (dc.trans t.dc.symm))).2
  have bound : (seen A x c v).card ≤ (hitsR A x ∪ hitsR A c).card + (hitsR A v).card :=
    card_union_le _ _
  have := card_union_add_card_inter (hitsR A x) (hitsR A c)
  have := q.six
  apply disjoint_left.mpr
  intro u l r
  have := card_pos.mpr (show (hitsR A x ∩ hitsR A c).Nonempty from ⟨u,mem_inter.mpr ⟨l,r⟩⟩)
  omega

theorem second_hit (p : Five A L) (t : Chain A L x b c y z) :
    hitsR A c ⊆ hitsR A z := by
  obtain ⟨dx,_,_,dy,dz⟩ := p.chain_degrees t
  have := (p.reach (p.sub t.tx) (p.sub t.ty) (p.sub t.tz) t.xy t.xz t.yz).1
  have q := (p.need_six t).1
  have := q.six
  have := q.seven
  have eq := eq_of_subset_of_card_le (seen_sub A x y z) (by omega)
  intro w i
  have hit := eq.symm.subset (mem_neighbors.mp i).1
  apply (mem_union.mp hit).resolve_left
  intro j
  rcases mem_union.mp j with l|r
  · exact disjoint_left.mp (p.chain_sevens_disjoint t) l i
  exact disjoint_left.mp (apart_neighbors p.rows.thin t.cy _) i r

theorem quiet (p : Five A L) (t : Chain A L x b c y z) {w : Point} (i : w ∈ hitsR A c) :
    (hitsR A w).card = 0 := by
  have sub : ({z,c} : Finset Point) ⊆ neighborsIn A (sixes A) w :=
    insert_subset (mem_neighbors.mpr ⟨p.sub t.tz,(mem_neighbors.mp (p.second_hit t i)).2.symm⟩)
      (singleton_subset_iff.mpr (mem_neighbors.mpr ⟨p.sub t.tc,(mem_neighbors.mp i).2.symm⟩))
  have enough := card_le_card sub
  rw [card_pair_eq_two_iff.mpr (mem_dual.mp t.cz).2.1] at enough
  have := (p.need_six t).1.at_seven (mem_neighbors.mp i).1
  unfold hitsR
  omega

end Erdos151.MarkSums.WalkDeficit.Five
