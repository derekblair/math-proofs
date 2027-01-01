import MathProofs.Erdos151.RamseyForkBalance

/-! In a fork with at least three doubles the two ends of an
isolated edge see different pairs. One pair is in the center
and the other must cross it. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x d e y : Point}

private theorem same_end (f : Fork A L x) (i : y ∈ triples L)
    (u : d ∈ twice L) (v : e ∈ twice L) (a : A.Adj y d) (b : A.Adj y e) :
    L e = L d := by
  have first : (L d).card = 2 := (mem_filter.mp u).2
  have last : (L e).card = 2 := (mem_filter.mp v).2
  rcases f.double_side first v with inc|out
  · exact eq_of_subset_of_card_le inc (by omega)
  have sep : Disjoint (L d) (L e) :=
    disjoint_left.mpr fun _ m n => mem_other.mp (out n) m
  have bound := card_le_card (union_subset
    (near_triple f.split.rows a) (near_triple f.split.rows b))
  rw [card_union_of_disjoint sep,first,last,other_three (mem_triple.mp i)] at bound
  omega

private theorem crossed (f : Fork A L x) (i : d ∈ twice L) (j : e ∈ twice L)
    (inc : L d ⊆ L x) (sep : Disjoint (L d) (L e)) : ¬ OnSide (L e) (L x) := by
  have first : (L d).card = 2 := (mem_filter.mp i).2
  have last : (L e).card = 2 := (mem_filter.mp j).2
  have k := mem_triple.mp f.center
  rintro (inside|out)
  · have bound := card_le_card (union_subset inc inside)
    rw [card_union_of_disjoint sep,first,last,k] at bound
    omega
  obtain ⟨_,C,_,sub,_,size,_,containsPair⟩ := f.ends (d := d) (double_spare f.split.rows first)
  obtain ⟨a,u,b,v,ne⟩ := one_lt_card.mp (show 1 < C.card by omega)
  have few : (other (L e) \ L x).card = 1 := by
    have away : L x ⊆ other (L e) := fun _ m => mem_other.mpr fun n => mem_other.mp (out n) m
    rw [card_sdiff_of_subset away,other,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,last,k]
  have forced (z) (m : z ∈ C) : L z = L d ∪ (other (L e) \ L x) := by
    have three := mem_triple.mp (mem_sdiff.mp (sub m)).1
    have outside : L e ⊆ other (L z) := by
      rcases f.side (sub m) last with both|yes
      · have bound := card_le_card (union_subset (containsPair z m) both)
        rw [card_union_of_disjoint sep,first,last,three] at bound
        omega
      exact yes
    have notin : ¬ L z ⊆ L x := fun inside => (mem_sdiff.mp (sub m)).2
      (mem_block.mpr (.inl (eq_of_subset_of_card_le inside (by omega))))
    obtain ⟨r,l,no⟩ := not_subset.mp notin
    have ri : r ∈ other (L e) \ L x :=
      mem_sdiff.mpr ⟨mem_other.mpr fun n => mem_other.mp (outside n) l,no⟩
    have rest : other (L e) \ L x ⊆ L z := by
      intro s si
      rw [card_le_one_iff.mp few.le si ri]
      exact l
    have := card_union_le (L d) (other (L e) \ L x)
    exact (eq_of_subset_of_card_le (union_subset (containsPair z m) rest) (by omega)).symm
  exact f.distinct (sub u) ne ((forced a u).trans (forced b v).symm)

def ForkPairs (A : SimpleGraph Point) (L : Point → Label) (x : Point) : Prop :=
  Fork A L x ∧ ∃ d ∈ twice L, ∃ e ∈ twice L, L d ⊆ L x ∧ ¬ OnSide (L e) (L x) ∧
    Disjoint (L d) (L e) ∧ ∀ z ∈ twice L, L z = L d ∨ L z = L e

theorem Seven127.fork_pairs (p : Seven127 A L) (many : 3 ≤ (twice L).card)
    (f : Fork A L x) : ForkPairs A L x := by
  obtain ⟨y,m⟩ := card_pos.mp (show 0 < (neighborsIn A (triples L) x).card by
    rw [f.degree]; omega)
  obtain ⟨d,i,hit⟩ := p.leaf_double many (mem_neighbors.mp m).1 (f.leaf m)
  have inc := near_triple p.rows hit
  rw [f.sides.2.2] at m
  rw [mem_cls.mp m,other_other] at inc
  have two : (L d).card = 2 := (mem_filter.mp i).2
  have finish (a b : Point) (u : a ∈ outsideFork L x) (v : b ∈ outsideFork L x)
      (edge : A.Adj a b) (left : A.Adj a d) : ForkPairs A L x := by
    have ta := (mem_sdiff.mp u).1
    have tb := (mem_sdiff.mp v).1
    obtain ⟨e,j,right⟩ := p.leaf_double many tb (f.partner v).1
    have sep := opposite_doubles p.rows ta tb edge left right
    refine ⟨f,d,i,e,j,inc,crossed f i j inc sep,sep,?_⟩
    intro z w
    have pair : (L z).card = 2 := (mem_filter.mp w).2
    exact (f.spend u v edge (double_spare p.rows pair)).imp
      (same_end f ta i w left) (same_end f tb j w right)
  obtain ⟨a,u,b,v,edge⟩ := f.isolated_edge
  exact (f.spend u v edge (double_spare p.rows two)).elim
    (finish a b u v edge) (finish b a v u edge.symm)

end Erdos151.MarkSums.TripleBlocks
