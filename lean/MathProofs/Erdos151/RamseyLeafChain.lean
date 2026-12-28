import MathProofs.Erdos151.RamseyLeafPath

/-! Orient the four-vertex block at its missing pair.
The two middle vertices are the common neighbors of the two sides. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point}

variable {K : Label}

theorem middle_two (p : Five A L) (i : x ∈ triples L)
    (j : y ∈ triples L) (m : z ∈ triples L) (ne : y ≠ z)
    (l : A.Adj x y) (r : A.Adj x z) : nt A L x = 2 := by
  have sub : ({y,z} : Finset Point) ⊆ neighborsIn A (triples L) x :=
    insert_subset (mem_neighbors.mpr ⟨j,l⟩) (singleton_subset_iff.mpr (mem_neighbors.mpr ⟨m,r⟩))
  have lower := card_le_card sub
  rw [card_pair_eq_two_iff.mpr ne] at lower
  exact le_antisymm ((card_le_card (opposite_class p.rows (mem_triple.mp i)
    (mem_cls.mpr rfl))).trans (p.copies (other_three (mem_triple.mp i)))) lower

theorem orient (p : Five A L) (k : K.card = 3) (four : (block L K).card = 4)
    (ix : x ∈ cls L K) (iy : y ∈ cls L (other K)) (out : ¬ A.Adj x y)
    (order : ns A x ≤ ns A y) : ∃ b c z, Chain A L x b c y z := by
  have := block_size L K
  have := p.copies k
  have := p.copies (other_three k)
  have l : (cls L K).card = 2 := by omega
  have r : (cls L (other K)).card = 2 := by omega
  obtain ⟨c,ic,xc,left,cy,dx⟩ := p.end_middle k ix iy out l r
  have turn := p.end_middle (other_three k) iy (by rwa [other_other] : x ∈ cls L (other (other K)))
    (fun e => out e.symm) r (by rwa [other_other])
  obtain ⟨b,ib,yb,right,bx,dy⟩ := turn
  obtain ⟨w,iw,xw,cw⟩ := p.common_copy k xc left
  have wb : w = b := mem_singleton.mp ((mem_insert.mp (right.subset iw)).resolve_left (by
    intro wy
    subst w
    exact out xw))
  have bc : A.Adj b c := wb ▸ cw.symm
  have sz : (triples L \ block L K).card = 1 := by
    rw [card_sdiff_of_subset (block_sub k),p.size,four]
  obtain ⟨z,eq⟩ := card_eq_one.mp sz
  obtain ⟨tz,off⟩ := mem_sdiff.mp (eq.symm.subset (mem_singleton_self _))
  have dz : nt A L z = 0 := by
    rw [nt,card_eq_zero,eq_empty_iff_forall_notMem]
    intro v m
    obtain ⟨j,e⟩ := mem_neighbors.mp m
    have i : v ∈ block L K := by
      by_contra n
      exact e.ne (mem_singleton.mp (eq.subset (mem_sdiff.mpr ⟨j,n⟩))).symm
    exact (mem_dual.mp (p.avoid_block k i tz off)).2.2 e.symm
  have mx : x ∈ block L K := mem_union_left _ ix
  have mc : c ∈ block L K := mem_union_left _ ic
  have my : y ∈ block L K := mem_union_right _ iy
  have mb : b ∈ block L K := mem_union_right _ ib
  have t := block_sub (L := L) k
  have xy : y ∈ dual A univ x := mem_dual.mpr ⟨mem_univ _,by
    rintro rfl
    exact (mem_dual.mp (p.pair_free k ix ic xc)).2.2 cy.symm,out⟩
  refine ⟨b,c,z,t mx,t mb,t mc,t my,tz,bx.symm,bc,cy,p.pair_free k ix ic xc,xy,
    p.pair_free (other_three k) ib iy yb.symm,p.avoid_block k mx tz off,
    p.avoid_block k mb tz off,p.avoid_block k mc tz off,p.avoid_block k my tz off,dx,
    p.middle_two (t mb) (t mx) (t mc) xc bx bc,
    p.middle_two (t mc) (t my) (t mb) yb cy bc.symm,dy,dz,?_,order⟩
  change triples L = ({x,c} ∪ {y,b}) ∪ {z}
  rw [← left,← right,← eq]
  change triples L = block L K ∪ (triples L \ block L K)
  rw [union_comm,sdiff_union_of_subset t]

theorem chain (p : Five A L) : ∃ x b c y z, Chain A L x b c y z := by
  obtain ⟨K,k,four⟩ := p.large_block
  obtain ⟨x,i,y,j,out⟩ := p.missing_edge k four
  rcases le_total (ns A x) (ns A y) with h|h
  · obtain ⟨b,c,z,t⟩ := p.orient k four i j out h
    exact ⟨x,b,c,y,z,t⟩
  obtain ⟨b,c,z,t⟩ := p.orient (other_three k) (by rwa [block_other]) j
    (by rwa [other_other] : x ∈ cls L (other (other K))) (fun e => out e.symm) h
  exact ⟨y,b,c,x,z,t⟩

end Erdos151.MarkSums.WalkDeficit.Five
