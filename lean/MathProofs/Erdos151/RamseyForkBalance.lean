import MathProofs.Erdos151.RamseyForkCells
import MathProofs.Erdos151.RamseyThreeMiss
import MathProofs.Erdos151.RamseyMarkSlots

/-! Count every double, including copies of the chosen pair.
The two restricted rows have ten places and the four opposite
rows have twenty-eight. Four triples already use twelve. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x d : Point}

theorem Fork.balance (f : Fork A L x) (two : (L d).card = 2) (inc : L d ⊆ L x) :
    (once L).card + 2*(twice L).card ≤ 26 := by
  have h := f.split.rows
  obtain ⟨B,_,sub,_,size,_,left,_⟩ := f.ends (d := d) (double_spare h two)
  let F := neighborsIn A (triples L) x
  let T := F ∪ B
  have dis : Disjoint F B := by
    apply disjoint_left.mpr
    intro y i j
    have eq : F = cls L (other (L x)) := f.sides.2.2
    rw [eq] at i
    exact (mem_sdiff.mp (sub j)).2 (mem_union_right _ i)
  have four : T.card = 4 := by
    change (F ∪ B).card = 4
    rw [card_union_of_disjoint dis,show F.card = 2 from f.degree,size]
  have three (y) (i : y ∈ T) : (L y).card = 3 := by
    apply mem_triple.mp
    rcases mem_union.mp i with m|m
    · exact (mem_neighbors.mp m).1
    exact (mem_sdiff.mp (sub m)).1
  have away (y) (i : y ∈ T) : L y ⊆ other (L d) := by
    rcases mem_union.mp i with m|m
    · exact fun _ u => mem_other.mpr fun v =>
        disjoint_left.mp (h.apart _ _ (mem_neighbors.mp m).2) (inc v) u
    exact left y m
  let D := (twice L).filter fun z => L z ⊆ L d
  let E := twice L \ D
  have ds : D ⊆ twice L := filter_subset _ _
  have pair (z) (i : z ∈ twice L) : (L z).card = 2 := (mem_filter.mp i).2
  have first := inside_slots (K := L d) (S := D) h (fun _ i => (mem_filter.mp i).2)
    (fun z i => (pair z (ds i)).ge)
  rw [sum_congr (s₁ := D) rfl (fun z i => pair z (ds i)),sum_const,smul_eq_mul,two] at first
  have sep : Disjoint T E := by
    apply disjoint_left.mpr
    intro z i j
    have := three z i
    have := pair z (mem_sdiff.mp j).1
    omega
  have labels (z) (i : z ∈ T ∪ E) : L z ⊆ other (L d) ∧ 2 ≤ (L z).card := by
    rcases mem_union.mp i with m|m
    · exact ⟨away z m,by have := three z m; omega⟩
    obtain ⟨j,out⟩ := mem_sdiff.mp m
    exact ⟨Or.resolve_left (f.double_side two j) (fun u => out (mem_filter.mpr ⟨j,u⟩)),
      (pair z j).ge⟩
  have last := inside_slots (S := T ∪ E) (K := other (L d)) h
    (fun z i => (labels z i).1) (fun z i => (labels z i).2)
  have k : (other (L d)).card = 4 := by
    rw [other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,two]
  rw [sum_union sep,sum_congr (s₁ := T) rfl three,sum_congr (s₁ := E) rfl
    (fun z i => pair z (mem_sdiff.mp i).1),sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    four,k] at last
  have count : E.card + D.card = (twice L).card := card_sdiff_add_card_eq_card ds
  have := private_split L (L d)
  omega

theorem Seven127.fork_limit (p : Seven127 A L) (many : 3 ≤ (twice L).card)
    (f : Fork A L x) : (once L).card + 2*(twice L).card ≤ 26 := by
  obtain ⟨y,i⟩ := card_pos.mp (show 0 < (neighborsIn A (triples L) x).card by
    rw [f.degree]; omega)
  obtain ⟨d,j,e⟩ := p.leaf_double many (mem_neighbors.mp i).1 (f.leaf i)
  have sub := near_triple p.rows e
  rw [f.sides.2.2] at i
  rw [mem_cls.mp i,other_other] at sub
  exact f.balance (mem_filter.mp j).2 sub

end Erdos151.MarkSums.TripleBlocks
