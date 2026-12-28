import MathProofs.Erdos151.RamseySixPairsCubicGraph

/-! One double on each side of an adjacent pair of triples accounts
for four different marks. Three more doubles cannot all use just
the remaining two marks when there are 21 private vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {D Z : Finset Point}
  {x y u v : Point}

theorem three_on_pair (h : Rows A L) (count : (once L).card = 21)
    (left : (L u).card = 2) (right : (L v).card = 2) (dis : Disjoint (L u) (L v))
    (num : Z.card = 3) (two : ∀ z ∈ Z, (L z).card = 2)
    (fromU : ∀ z ∈ Z, A.Adj u z) (fromV : ∀ z ∈ Z, A.Adj v z) : False := by
  let K := L u ∪ L v
  have four : K.card = 4 := by unfold K; rw [card_union_of_disjoint dis,left,right]
  have pair : (other K).card = 2 := by
    rw [other,card_sdiff_of_subset (subset_univ K),card_univ,Fintype.card_fin,four]
  have inc (z) (m : z ∈ Z) : L z ⊆ other K := by
    intro a i
    exact mem_other.mpr fun j => (mem_union.mp j).elim
      (fun k => disjoint_left.mp (h.apart _ _ (fromU z m)) k i)
      (fun k => disjoint_left.mp (h.apart _ _ (fromV z m)) k i)
  have cap := inside_slots h inc (fun z m => (two z m).ge)
  rw [sum_congr rfl two,sum_const,smul_eq_mul,num,pair] at cap
  have rest := private_bound h K
  rw [four] at rest
  have := private_split L K
  omega

theorem cubic_impossible (h : Rows A L) (size : D.card = 6)
    (two : ∀ z ∈ D, (L z).card = 2) (count : (once L).card = 21)
    (a : (L x).card = 3) (b : (L y).card = 3)
    (dx : (neighborsIn A univ x).card ≤ 5) (e : A.Adj x y)
    (big : 2 ≤ (neighborsIn A D x).card)
    (sum : (neighborsIn A D x).card + (neighborsIn A D y).card = 3)
    (m : mass A D = 18) : False := by
  let B := neighborsIn A D x
  let C := neighborsIn A D y
  let S := B ∪ C
  have sub : S ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have dis : Disjoint B C := Eight128.apart h.thin.tf e D
  have three : S.card = 3 := (card_union_of_disjoint dis).trans sum
  have num : (D \ S).card = 3 := by rw [card_sdiff_of_subset sub,size,three]
  have out : x ∉ D := by intro i; have := two x i; omega
  have out' : y ∉ D := by intro i; have := two y i; omega
  have low (z) (i : z ∈ D) : (neighborsIn A univ z).card ≤ 7 := by
    have := h.degree z
    have := two z i
    omega
  obtain ⟨one,few⟩ := cubic_sides h.thin size m low out out' dx e big sum
  have allEdges := cubic_full h.thin.tf sub three size m few
  obtain ⟨u,i⟩ := card_pos.mp (show 0 < (neighborsIn A D x).card by omega)
  obtain ⟨v,j⟩ := card_pos.mp (show 0 < (neighborsIn A D y).card by omega)
  obtain ⟨du,xu⟩ := mem_neighbors.mp i
  obtain ⟨dv,yv⟩ := mem_neighbors.mp j
  have apart := opposite_doubles h (mem_triple.mpr a) (mem_triple.mpr b) e xu yv
  exact three_on_pair h count (two u du) (two v dv) apart num
    (fun z k => two z (mem_sdiff.mp k).1)
    (allEdges u (mem_union_left _ i)) (allEdges v (mem_union_right _ j))

end Erdos151.MarkSums.SixPairs
