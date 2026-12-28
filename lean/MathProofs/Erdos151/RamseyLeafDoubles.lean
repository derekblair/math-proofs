import MathProofs.Erdos151.RamseyMissedGroups
import MathProofs.Erdos151.RamseyTwinSupport

/-! Delete the two leaves first. The missed double survives at
degree four and has only one neighbor exclusive to each leaf. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x a b y z : Point}

theorem MissedPair.avoids (p : MissedPair A L x a b) (m : y ∈ triples L) :
    x ∈ dual A univ y := by
  have ne : x ≠ y := by
    intro eq
    have := mem_triple.mp m
    rw [← eq,p.two] at this
    omega
  exact mem_dual.mpr ⟨mem_univ _,ne,fun e => p.miss ⟨y,mem_neighbors.mpr ⟨m,e.symm⟩⟩⟩

theorem MissedPair.lost_doubles (p : MissedPair A L x a b)
    (m : y ∈ neighborsIn A (triples L) a) :
    (neighborsIn A (triples L) y).card = 1 ∧
      2 ≤ (neighborsIn A (twice L) y).card ∧
      neighborsIn A (twice L) y ⊆ label A univ y x := by
  obtain ⟨t,e⟩ := mem_neighbors.mp m
  have k := mem_triple.mp p.first.mem
  have opp := opposite_class p.data.rows k (x := a) (mem_cls.mpr rfl)
  have sub := opposite_class p.data.rows (other_three k) (opp m)
  rw [other_other] at sub
  have one : (neighborsIn A (triples L) y).card = 1 := by
    have size := p.three
    rw [block_size] at size
    have := p.first.deg
    have := card_le_card opp
    have := card_le_card sub
    have := card_pos.mpr (show (neighborsIn A (triples L) y).Nonempty from
      ⟨a,mem_neighbors.mpr ⟨p.first.mem,e.symm⟩⟩)
    omega
  refine ⟨one,p.data.leaf t one,?_⟩
  intro d i
  obtain ⟨w,f⟩ := mem_neighbors.mp i
  have ne : x ≠ d := by
    rintro rfl
    exact (mem_dual.mp (p.avoids t)).2.2 f
  exact mem_label.mpr ⟨mem_univ _,f,p.data.all_others p.two.ge p.miss w ne⟩

theorem MissedPair.leaf_common (p : MissedPair A L x a b)
    (i : y ∈ neighborsIn A (triples L) a) (j : z ∈ neighborsIn A (triples L) a)
    (ne : y ≠ z) : (label A univ y z).card = 2 := by
  obtain ⟨l,e⟩ := mem_neighbors.mp i
  obtain ⟨r,f⟩ := mem_neighbors.mp j
  let D := neighborsIn A (twice L) y ∩ neighborsIn A (twice L) z
  have sub : insert a D ⊆ label A univ y z := by
    intro d t
    rcases mem_insert.mp t with rfl|t
    · exact mem_label.mpr ⟨mem_univ _,e.symm,f.symm⟩
    obtain ⟨u,v⟩ := mem_inter.mp t
    exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp u).2,(mem_neighbors.mp v).2⟩
  have out : a ∉ D := by
    intro m
    have two : (L a).card = 2 := (mem_filter.mp (mem_neighbors.mp (mem_inter.mp m).1).1).2
    have := mem_triple.mp p.first.mem
    omega
  have low := card_le_card sub
  rw [card_insert_of_notMem out] at low
  have avoid {v} (t : v ∈ triples L) : neighborsIn A (twice L) v ⊆ (twice L).erase x := by
    intro d m
    obtain ⟨u,g⟩ := mem_neighbors.mp m
    exact mem_erase.mpr ⟨fun eq => (mem_dual.mp (p.avoids t)).2.2 (by rwa [← eq]),u⟩
  have cap := card_le_card (union_subset (avoid l) (avoid r))
  rw [card_erase_of_mem (show x ∈ twice L from mem_filter.mpr ⟨mem_univ _,p.two⟩),
    p.data.four] at cap
  have := (p.lost_doubles i).2.1
  have := (p.lost_doubles j).2.1
  have := card_union_add_card_inter (neighborsIn A (twice L) y) (neighborsIn A (twice L) z)
  have := LowPairs.common p.data.rows.thin ne (p.data.low l) (p.data.low r) (by decide)
  unfold D at low
  omega

end Erdos151.MarkSums.TripleBlocks
