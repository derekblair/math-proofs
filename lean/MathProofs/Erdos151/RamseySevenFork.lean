import MathProofs.Erdos151.RamseySevenBlocks

/-! Outside a path on three triples there are four vertices of
degree one, with their partners also outside the path. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

structure Fork (A : SimpleGraph Point) (L : Point → Label) (x : Point) : Prop where
  split : SplitSeven A L
  center : x ∈ triples L
  degree : (neighborsIn A (triples L) x).card = 2

theorem SplitSeven.fork (p : SplitSeven A L) : ∃ a, Fork A L a := by
  by_contra! no
  have one (a) (i : a ∈ triples L) : (neighborsIn A (triples L) a).card = 1 := by
    have pos := card_pos.mpr (p.hit a (by have := mem_triple.mp i; omega))
    have ne : (neighborsIn A (triples L) a).card ≠ 2 := fun d => no a ⟨p,i,d⟩
    have := p.cap a i
    have := block_degree p.rows i
    omega
  obtain ⟨_,even⟩ := mass_even A (triples L)
  rw [mass,sum_congr rfl one,sum_const,smul_eq_mul,p.size] at even
  omega

theorem Fork.sides (f : Fork A L x) :
    (block L (L x)).card = 3 ∧ (cls L (L x)).card = 1 ∧
      neighborsIn A (triples L) x = cls L (other (L x)) := by
  have own : x ∈ cls L (L x) := mem_cls.mpr rfl
  have sub := opposite_class f.split.rows (mem_triple.mp f.center) own
  have := card_le_card sub
  have := card_pos.mpr (show (cls L (L x)).Nonempty from ⟨x,own⟩)
  have := f.degree
  have := f.split.cap x f.center
  have := block_size L (L x)
  exact ⟨by omega,by omega,eq_of_subset_of_card_le sub (by omega)⟩

theorem Fork.leaf (f : Fork A L x) (i : y ∈ neighborsIn A (triples L) x) :
    (neighborsIn A (triples L) y).card = 1 := by
  obtain ⟨_,one,eq⟩ := f.sides
  have pos := card_pos.mpr (show (neighborsIn A (triples L) y).Nonempty from
    ⟨x,mem_neighbors.mpr ⟨f.center,(mem_neighbors.mp i).2.symm⟩⟩)
  rw [eq] at i
  have sub := opposite_class f.split.rows (other_three (mem_triple.mp f.center)) i
  rw [other_other] at sub
  have := card_le_card sub
  omega

def outsideFork (L : Point → Label) (x : Point) := triples L \ block L (L x)

theorem Fork.four (f : Fork A L x) : (outsideFork L x).card = 4 := by
  rw [outsideFork,card_sdiff_of_subset (block_sub (mem_triple.mp f.center)),f.split.size,f.sides.1]

theorem Fork.partner (f : Fork A L x) (i : y ∈ outsideFork L x) :
    (neighborsIn A (triples L) y).card = 1 ∧ (neighborsIn A (outsideFork L x) y).card = 1 := by
  obtain ⟨j,out⟩ := mem_sdiff.mp i
  have k := mem_triple.mp j
  have hit := card_pos.mpr (f.split.hit y (by omega))
  have := f.split.apart x f.center y j out
  have := f.sides.1
  have := block_degree f.split.rows j
  have eq : neighborsIn A (triples L) y = neighborsIn A (outsideFork L x) y := by
    refine Subset.antisymm ?_ (filter_subset_filter _ sdiff_subset)
    intro z m
    have v := opposite_class f.split.rows k (x := y) (mem_cls.mpr rfl) m
    have u : z ∈ block L (L y) := mem_union_right _ v
    exact mem_neighbors.mpr ⟨mem_sdiff.mpr ⟨(mem_neighbors.mp m).1,
      fun b => disjoint_left.mp (block_disjoint out) b u⟩,(mem_neighbors.mp m).2⟩
  rw [← eq]
  exact ⟨by omega,by omega⟩

end Erdos151.MarkSums.TripleBlocks
