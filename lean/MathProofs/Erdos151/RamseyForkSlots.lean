import MathProofs.Erdos151.RamseyForkEnds
import MathProofs.Erdos151.RamseyMarkSlots

/-! A double forces a private group of size at most three on
the common label of the two leaves. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x d : Point}

private theorem row_room (h : Rows A L) {a : Fin 6} {S : Finset Point}
    (many : ∀ y ∈ S, 2 ≤ (L y).card) (uses : ∀ y ∈ S, a ∈ L y) :
    S.card + (group L a).card ≤ 8 := by
  have sub : S ∪ group L a ⊆ row L a := by
    intro y i
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp i with m|m
    · exact uses y m
    rw [(mem_filter.mp m).2]
    exact mem_singleton_self _
  have dis : Disjoint S (group L a) := by
    apply disjoint_left.mpr
    intro y i j
    have n := many y i
    rw [(mem_filter.mp j).2,card_singleton] at n
    omega
  rw [← card_union_of_disjoint dis]
  exact (card_le_card sub).trans (h.thin.cap _ (subset_univ _) (h.row_ind a))

/-- Three triples inside four marks have a common mark. -/
private theorem meet_three {U V W K : Label} (u : U ⊆ K) (v : V ⊆ K) (w : W ⊆ K)
    (i : U.card = 3) (j : V.card = 3) (k : W.card = 3) (four : K.card = 4) :
    ∃ a ∈ U, a ∈ V ∧ a ∈ W := by
  have sub : U ∩ V ⊆ K := fun _ m => u (mem_inter.mp m).1
  have := card_le_card (union_subset u v)
  have := card_union_add_card_inter U V
  have := card_le_card (union_subset sub w)
  have := card_union_add_card_inter (U ∩ V) W
  obtain ⟨a,m⟩ := card_pos.mp (show 0 < ((U ∩ V) ∩ W).card by omega)
  obtain ⟨n,r⟩ := mem_inter.mp m
  exact ⟨a,(mem_inter.mp n).1,(mem_inter.mp n).2,r⟩

theorem Fork.leaf_witness (p : Fork A L x) (two : (L d).card = 2) :
    ∃ a ∈ other (L x), (group L a).card ≤ 3 ∧ (L d ⊆ L x ∨ a ∈ L d) := by
  have h := p.split.rows
  obtain ⟨B,C,b,c,nb,nc,left,right⟩ := p.ends (d := d) (double_spare h two)
  let F := neighborsIn A (triples L) x
  have leaves : F = cls L (other (L x)) := p.sides.2.2
  have both {S : Finset Point} (sub : S ⊆ outsideFork L x) (n : S.card = 2) :
      (F ∪ S).card = 4 ∧ ∀ y ∈ F ∪ S, (L y).card = 3 := by
    have dis : Disjoint F S := by
      apply disjoint_left.mpr
      intro y i j
      rw [leaves] at i
      exact (mem_sdiff.mp (sub j)).2 (mem_union_right _ i)
    have sz : F.card = 2 := p.degree
    refine ⟨by rw [card_union_of_disjoint dis,sz,n],?_⟩
    intro y i
    apply mem_triple.mp
    rcases mem_union.mp i with m|m
    · exact (mem_neighbors.mp m).1
    exact (mem_sdiff.mp (sub m)).1
  by_cases inc : L d ⊆ L x
  · have sub : other (L x) ⊆ other (L d) :=
      fun _ i => mem_other.mpr fun j => mem_other.mp i (inc j)
    have size : (other (L d)).card = 4 := by
      rw [other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,two]
    obtain ⟨sz,three⟩ := both b nb
    obtain ⟨y,z,_,eq⟩ := card_eq_two.mp nb
    have i : y ∈ B := by rw [eq]; simp
    have j : z ∈ B := by rw [eq]; simp
    obtain ⟨a,m,u,v⟩ := meet_three sub (left y i) (left z j)
      (other_three (mem_triple.mp p.center)) (three y (mem_union_right _ i))
      (three z (mem_union_right _ j)) size
    have labels (w) (t : w ∈ F ∪ B) : L w ⊆ other (L d) ∧ a ∈ L w := by
      rcases mem_union.mp t with q|q
      · rw [leaves] at q
        rw [mem_cls.mp q]
        exact ⟨sub,m⟩
      refine ⟨left w q,?_⟩
      rw [eq,mem_insert,mem_singleton] at q
      rcases q with rfl|rfl
      · exact u
      exact v
    have bound := mark_slots h (S := F ∪ B) (fun w t => (labels w t).1)
      (fun w t => by have := three w t; omega) (sub m)
    have count := card_le_card (show F ∪ B ⊆ (F ∪ B).filter fun w => a ∈ L w from
      fun w t => mem_filter.mpr ⟨t,(labels w t).2⟩)
    exact ⟨a,m,by omega,.inl inc⟩
  obtain ⟨a,u,v⟩ := not_subset.mp inc
  obtain ⟨sz,three⟩ := both c nc
  have out : d ∉ F ∪ C := fun i => by have := three d i; omega
  have many (y) (i : y ∈ insert d (F ∪ C)) : 2 ≤ (L y).card := by
    rcases mem_insert.mp i with rfl|j
    · exact two.ge
    rw [three y j]
    omega
  have uses (y) (i : y ∈ insert d (F ∪ C)) : a ∈ L y := by
    rcases mem_insert.mp i with rfl|j
    · exact u
    rcases mem_union.mp j with m|m
    · rw [leaves] at m
      rw [mem_cls.mp m,mem_other]
      exact v
    exact right y m u
  have bound := row_room h many uses
  rw [card_insert_of_notMem out,sz] at bound
  exact ⟨a,mem_other.mpr v,by omega,.inr u⟩

theorem Fork.leaf_room (p : Fork A L x) (two : (L d).card = 2) :
    ∃ a ∈ other (L x), (group L a).card ≤ 3 := by
  obtain ⟨a,m,small,_⟩ := p.leaf_witness two
  exact ⟨a,m,small⟩

end Erdos151.MarkSums.TripleBlocks
