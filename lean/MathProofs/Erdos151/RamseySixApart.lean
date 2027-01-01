import MathProofs.Erdos151.RamseySixApartCover

/-! Six distinct doubles and two separate triples. If a double
misses both triples, every vertex outside the larger neighborhood
must see two vertices within it. That makes the outside independent. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point}
  {x y : Point}

theorem large_side (h : Rows A L) (size : D.card = 6) (two : ∀ z ∈ D, (L z).card = 2)
    (inj : Set.InjOn L ↑D) (a : (L x).card = 3) (dx : (neighborsIn A univ x).card ≤ 5)
    (big : 3 ≤ (neighborsIn A D x).card) (many : 16 ≤ mass A D) : False := by
  let B := neighborsIn A D x
  let R := D \ B
  have sub : B ⊆ D := filter_subset _ _
  have rem : R ⊆ D := sdiff_subset
  have small : R.card ≤ 3 := by
    have eq : R.card + B.card = 6 := (card_sdiff_add_card_eq_card sub).trans size
    change 3 ≤ B.card at big
    omega
  have cap := (LowPairs.mass_bound h.thin.tf R).trans (Nat.pow_le_pow_left small 2)
  have out : x ∉ D := by intro m; have := two x m; omega
  have low (z) (m : z ∈ D) : (neighborsIn A univ z).card ≤ 7 := by
    have := h.degree z
    have := two z m
    omega
  have bound (z) (m : z ∈ R) : (neighborsIn A B z).card ≤ 2 :=
    side_common (i := 0) h.thin low out dx z (rem m)
  have total := links_join (G := A) (show Disjoint R B from sdiff_disjoint)
  have zero : mass A B = 0 := links_independent (side_ind h.thin.tf D x)
  rw [show R ∪ B = D from sdiff_union_of_subset sub,zero] at total
  unfold links at total
  have inside (z) (m : z ∈ R) : L z ⊆ L x := by
    apply back_pair h two inj a
    change 2 ≤ (neighborsIn A B z).card
    by_contra! few
    have t := sum_lt_sum bound ⟨z,m,few⟩
    rw [sum_const,smul_eq_mul] at t
    omega
  have ind : Independent A R := by
    intro u v i j e
    have c := card_le_card (union_subset (inside u i) (inside v j))
    rw [card_union_of_disjoint (h.apart _ _ e),two u (rem i),two v (rem j),a] at c
    omega
  have none : mass A R = 0 := links_independent ind
  have := sum_le_sum bound
  rw [sum_const,smul_eq_mul] at this
  omega

set_option maxHeartbeats 600000 in
theorem apart_impossible {i j : ℕ} (h : Rows A L) (size : D.card = 6)
    (two : ∀ z ∈ D, (L z).card = 2) (inj : Set.InjOn L ↑D)
    (count : (once L).card = 21) (ne : x ≠ y) (a : (L x).card = 3) (b : (L y).card = 3)
    (dx : (neighborsIn A univ x).card ≤ 5+i) (dy : (neighborsIn A univ y).card ≤ 5+j)
    (need : 36 + 4*(i+j) ≤
      4*((neighborsIn A D x).card+(neighborsIn A D y).card) + mass A D) : False := by
  let B := neighborsIn A D x
  let C := neighborsIn A D y
  let Z := D \ (B ∪ C)
  have sub : B ∪ C ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have small : (B ∩ C).card ≤ i+j := by
    have inc : B ∩ C ⊆ label A univ x y := fun _ m => mem_label.mpr
      ⟨mem_univ _,(mem_neighbors.mp (mem_inter.mp m).1).2,(mem_neighbors.mp (mem_inter.mp m).2).2⟩
    have := card_le_card inc
    have := LowPairs.common h.thin ne dx dy (by omega)
    omega
  have part : Z.card + (B ∪ C).card = D.card := card_sdiff_add_card_eq_card sub
  have split := card_union_add_card_inter B C
  change 36 + 4*(i+j) ≤ 4*(B.card+C.card) + mass A D at need
  by_cases empty : Z.card = 0
  · have allD : B ∪ C = D := eq_of_subset_of_card_le sub (by omega)
    exact covered h size two inj count a b allD (by omega)
  by_cases hit : 0 < (B ∩ C).card
  · obtain ⟨v,m⟩ := card_pos.mp hit
    obtain ⟨l,r⟩ := mem_inter.mp m
    have inc : neighborsIn A D v ⊆ Z := by
      intro z u
      obtain ⟨p,e⟩ := mem_neighbors.mp u
      exact mem_sdiff.mpr ⟨p,fun t => (mem_union.mp t).elim
        (fun q => side_ind h.thin.tf D x l q e) (fun q => side_ind h.thin.tf D y r q e)⟩
    have := six_delete h.thin.tf size (mem_neighbors.mp l).1
    have := card_le_card inc
    omega
  have cap := LowPairs.mass_bound h.thin.tf D
  rw [size] at cap
  have many : 16 ≤ mass A D := by omega
  have big : 3 ≤ B.card ∨ 3 ≤ C.card := by omega
  rcases big with bx|cy
  · exact large_side h size two inj a (by omega) bx many
  exact large_side h size two inj b (by omega) cy many

end Erdos151.MarkSums.SixPairs
