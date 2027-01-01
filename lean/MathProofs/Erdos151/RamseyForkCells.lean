import MathProofs.Erdos151.RamseyForkEnds

/-! A double fits both partitions of the isolated edges. Two
overlapping pairs must agree, since the two occupied sides that
contain one pair have different third marks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x d y z : Point}

theorem Fork.side (p : Fork A L x) (i : y ∈ outsideFork L x) (two : (L d).card = 2) :
    OnSide (L d) (L y) := by
  obtain ⟨w,m⟩ := card_pos.mp (show 0 < (neighborsIn A (outsideFork L x) y).card by
    rw [(p.partner i).2]; omega)
  obtain ⟨j,e⟩ := mem_neighbors.mp m
  have u := (mem_sdiff.mp i).1
  have v := (mem_sdiff.mp j).1
  rcases p.spend i j e (double_spare p.split.rows two) with h|h
  · exact side_opposite p.split.rows h.symm (self_block _ _)
  exact side_opposite p.split.rows h.symm (mem_union_right _
    (opposite_class p.split.rows (mem_triple.mp u) (x := y) (mem_cls.mpr rfl)
      (mem_neighbors.mpr ⟨v,e⟩)))

theorem Fork.distinct (p : Fork A L x) (i : y ∈ outsideFork L x)
    (ne : y ≠ z) : L y ≠ L z := by
  intro eq
  obtain ⟨u,out⟩ := mem_sdiff.mp i
  have k := mem_triple.mp u
  have both : 1 < (cls L (L y)).card := one_lt_card.mpr
    ⟨y,mem_cls.mpr rfl,z,mem_cls.mpr eq.symm,ne⟩
  have opp := opposite_class p.split.rows k (x := y) (mem_cls.mpr rfl)
  have := card_le_card opp
  have := (p.partner i).1
  have bound := p.split.apart x p.center y u out
  rw [p.sides.1,block_size L (L y)] at bound
  omega

theorem Fork.double_side (p : Fork A L x) (two : (L d).card = 2)
    (v : z ∈ twice L) : OnSide (L z) (L d) := by
  obtain ⟨_,C,_,sub,_,size,_,inc⟩ := p.ends (d := d) (double_spare p.split.rows two)
  obtain ⟨a,i,b,j,ne⟩ := one_lt_card.mp (show 1 < C.card by omega)
  by_cases outside : L z ⊆ other (L d)
  · exact .inr outside
  obtain ⟨r,u,t⟩ := not_subset.mp outside
  have m : r ∈ L d := by by_contra no; exact t (mem_other.mpr no)
  have inside (y) (k : y ∈ C) : L z ⊆ L y :=
    Or.resolve_right (p.side (sub k) (d := z) (mem_filter.mp v).2)
      (fun miss => mem_other.mp (miss u) (inc y k m))
  have small : (L a ∩ L b).card ≤ 2 := by
    by_contra! large
    have left := mem_triple.mp (mem_sdiff.mp (sub i)).1
    have right := mem_triple.mp (mem_sdiff.mp (sub j)).1
    have l : L a ∩ L b = L a := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h : L a ∩ L b = L b := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact p.distinct (sub i) ne (l.symm.trans h)
  have eq : L d = L a ∩ L b := eq_of_subset_of_card_le
    (fun _ w => mem_inter.mpr ⟨inc a i w,inc b j w⟩) (by omega)
  left
  rw [eq]
  exact fun _ w =>
    mem_inter.mpr ⟨inside a i w,inside b j w⟩

end Erdos151.MarkSums.TripleBlocks
