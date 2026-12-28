import MathProofs.Erdos151.RamseySixPairs

/-! Two distinct double labels use at least three marks. At most
three distinct pairs fit on the remaining marks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point} {x y : Point}

private theorem pair_room (p : Data A L D) (inj : Set.InjOn L ↑D)
    {K : Label} (k : K.card ≤ 3) : (insidePairs L D K).card ≤ 3 := by
  have sub : (insidePairs L D K).image L ⊆ K.powersetCard 2 := by
    intro M i
    obtain ⟨v,m,rfl⟩ := mem_image.mp i
    exact mem_powersetCard.mpr ⟨(mem_filter.mp m).2,p.two v (mem_filter.mp m).1⟩
  have ni : Set.InjOn L ↑(insidePairs L D K) :=
    fun _ i _ j => inj (mem_filter.mp i).1 (mem_filter.mp j).1
  have bound := card_le_card sub
  rw [card_image_of_injOn ni,card_powersetCard] at bound
  have small : ∀ n ≤ 3, Nat.choose n 2 ≤ 3 := by decide +kernel
  exact bound.trans (small _ k)

theorem Data.three_pairs (p : Data A L D) (inj : Set.InjOn L ↑D)
    {K : Label} (k : K.card = 3) : (insidePairs L D K).card ≤ 3 :=
  pair_room p inj k.le

theorem Data.overlap_small (p : Data A L D) (inj : Set.InjOn L ↑D)
    (a : (L x).card = 3) (b : (L y).card = 3)
    (many : 2 ≤ (neighborsIn A D x ∩ neighborsIn A D y).card) :
    (neighborsIn A D x ∪ neighborsIn A D y).card ≤ 3 := by
  have hit : neighborsIn A D x ∩ neighborsIn A D y ⊆ neighborsIn A (neighborsIn A D x) y :=
    fun _ m => mem_neighbors.mpr ⟨(mem_inter.mp m).1,(mem_neighbors.mp (mem_inter.mp m).2).2⟩
  have sub : L y ⊆ L x := back_pair p.rows p.two inj a (many.trans (card_le_card hit))
  have eq : L y = L x := eq_of_subset_of_card_le sub (by omega)
  have left : neighborsIn A D x ⊆ insidePairs L D (other (L x)) := fits p.rows
  have right : neighborsIn A D y ⊆ insidePairs L D (other (L y)) := fits p.rows
  rw [eq] at right
  exact (card_le_card (union_subset left right)).trans (p.three_pairs inj (other_three a))

theorem Data.no_four (p : Data A L D) (inj : Set.InjOn L ↑D)
    {B C : Finset Point} (sb : B ⊆ D) (sc : C ⊆ D) (two : B.card = 2) (four : C.card = 4)
    (cross : ∀ u ∈ B, ∀ v ∈ C, A.Adj u v) : False := by
  obtain ⟨u,i,v,j,ne⟩ := one_lt_card.mp (show 1 < B.card by omega)
  have big : 3 ≤ (L u ∪ L v).card := by
    by_contra! few
    have := p.two u (sb i)
    have := p.two v (sb j)
    have l : L u = L u ∪ L v := eq_of_subset_of_card_le subset_union_left (by omega)
    have r : L v = L u ∪ L v := eq_of_subset_of_card_le subset_union_right (by omega)
    exact ne (inj (sb i) (sb j) (l.trans r.symm))
  have small : (other (L u ∪ L v)).card ≤ 3 := by
    rw [other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have sub : C ⊆ insidePairs L D (other (L u ∪ L v)) := by
    intro z m
    refine mem_filter.mpr ⟨sc m,?_⟩
    intro a h
    apply mem_other.mpr
    intro t
    exact (mem_union.mp t).elim
      (fun k => disjoint_left.mp (p.rows.apart _ _ (cross u i z m)) k h)
      (fun k => disjoint_left.mp (p.rows.apart _ _ (cross v j z m)) k h)
  have := (card_le_card sub).trans (pair_room p inj small)
  omega

end Erdos151.MarkSums.SixPairs
