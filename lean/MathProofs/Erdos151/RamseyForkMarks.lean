import MathProofs.Erdos151.RamseyForkContacts

/-! Four triples and the second double lie on the four marks
outside the first double. The four restricted rows have at most
seven entries each, leaving room for fourteen private vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

variable {d f : Point}

theorem Fork.four_hits (p : Fork A L x) (lo : 256 ≤ mass A univ) (ne : d ≠ f)
    (first : (L d).card = 2) (second : (L f).card = 2) (miss : ¬ L f ⊆ L x) :
    4 ≤ (neighborsIn A (triples L) d).card := by
  have same := p.sides.2.2
  have sub : neighborsIn A (triples L) x ∪ neighborsIn A (outsideFork L x) d ⊆
      neighborsIn A (triples L) d := by
    intro z i
    rcases mem_union.mp i with j|j
    · have m := (mem_neighbors.mp j).1
      have e := spare_doubles p.split.rows lo p.split.size ne first second m (p.leaf j)
      refine mem_neighbors.mpr ⟨m,(e.resolve_right ?_).symm⟩
      intro edge
      apply miss
      intro a u
      by_contra out
      have w : a ∈ L z := by
        rw [same] at j
        rw [mem_cls.mp j,mem_other]
        exact out
      exact disjoint_left.mp (p.split.rows.apart _ _ edge) w u
    obtain ⟨m,e⟩ := mem_neighbors.mp j
    exact mem_neighbors.mpr ⟨(mem_sdiff.mp m).1,e⟩
  have sep : Disjoint (neighborsIn A (triples L) x) (neighborsIn A (outsideFork L x) d) := by
    apply disjoint_left.mpr
    intro z i j
    rw [same] at i
    exact (mem_sdiff.mp (mem_neighbors.mp j).1).2 (mem_union_right _ i)
  have count := card_le_card sub
  rw [card_union_of_disjoint sep,p.degree] at count
  have := p.two_contacts lo ne first second
  omega

private theorem four_slots (h : Rows A L) (first : (L d).card = 2)
    (second : (L f).card = 2) (sep : Disjoint (L d) (L f))
    (hits : 4 ≤ (neighborsIn A (triples L) d).card) : (once L).card ≤ 22 := by
  let S := neighborsIn A (triples L) d
  have three (z) (i : z ∈ S) := mem_triple.mp (mem_neighbors.mp i).1
  have out : f ∉ S := fun i => by have := three f i; omega
  have inside (z) (i : z ∈ insert f S) : L z ⊆ other (L d) := by
    intro a j
    apply mem_other.mpr
    intro k
    rcases mem_insert.mp i with rfl|m
    · exact disjoint_left.mp sep k j
    exact disjoint_left.mp (h.apart _ _ (mem_neighbors.mp m).2) k j
  have many (z) (i : z ∈ insert f S) : 2 ≤ (L z).card := by
    rcases mem_insert.mp i with rfl|m
    · exact second.ge
    have := three z m
    omega
  have four : (other (L d)).card = 4 := by
    rw [other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,first]
  have upper := inside_slots h inside many
  rw [sum_insert out,second,sum_congr rfl three,sum_const,smul_eq_mul,four] at upper
  have bound := private_bound h (L d)
  rw [first] at bound
  have := private_split L (L d)
  change 4 ≤ S.card at hits
  omega

theorem Fork.private_limit (p : Fork A L x) (lo : 256 ≤ mass A univ)
    (ne : d ≠ f) (first : (L d).card = 2) (second : (L f).card = 2) :
    (once L).card ≤ 22 := by
  have sep := p.separate lo ne first second
  by_cases inc : L f ⊆ L x
  · have miss : ¬ L d ⊆ L x := by
      intro sub
      have bound := card_le_card (union_subset sub inc)
      rw [card_union_of_disjoint sep,first,second,mem_triple.mp p.center] at bound
      omega
    exact four_slots p.split.rows second first sep.symm (p.four_hits lo ne.symm second first miss)
  exact four_slots p.split.rows first second sep (p.four_hits lo ne first second inc)

end Erdos151.MarkSums.TripleBlocks
