import MathProofs.Erdos151.RamseyPocketBalance
import MathProofs.Erdos151.RamseyPocketExchange

/-! Any short row of a layer with nonempty labels gives a pair of
degree-seven cuts. This uses neither an orientation nor a total
degree on the short row. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {w : Fin 6} {f : Fin 34 → Fin 6} {z y : Fin 34}

private theorem Rows.second_mark (h : Rows A L) (five : (row L w).card = 5)
    (names : (row L w).image f = univ.erase w) :
    ∃ z ∈ row L w, ∃ y ∈ row L w, f y ∈ L z ∧ f y ≠ w := by
  by_contra none
  have sub : row L w ⊆ group L w := by
    intro x i
    refine mem_filter.mpr ⟨mem_univ _,Subset.antisymm ?_
      (singleton_subset_iff.mpr (mem_filter.mp i).2)⟩
    intro a j
    apply mem_singleton.mpr
    by_contra ne
    have in_image : a ∈ (row L w).image f := by
      rw [names]
      exact mem_erase.mpr ⟨ne,mem_univ _⟩
    obtain ⟨y,m,rfl⟩ := mem_image.mp in_image
    exact none ⟨x,i,y,m,j,ne⟩
  have := (card_le_card sub).trans (h.private_cap w)
  omega

private theorem Rows.first_cut (h : Rows A L) (five : (row L w).card = 5)
    (cross : ∀ x, x ∉ row L w → (neighborsIn A (row L w) x).Nonempty)
    (i : z ∈ row L w) {a : Fin 6} (m : a ∈ L z) (ne : a ≠ w) :
    PairShape A (row L w) z := by
  obtain ⟨lo,cut⟩ := short_degree h.thin (h.row_ind w) five cross i
  have two := one_lt_card.mpr ⟨a,m,w,(mem_filter.mp i).2,ne⟩
  have := h.degree z
  exact (cut (by omega)).pair_shape h.thin (h.row_ind w) five cross i

/-- A mark carried at z loses at least z itself in the exchange.
Its new degree is therefore at most seven, and domination forces equality. -/
private theorem Rows.second_cut (h : Rows A L) (five : (row L w).card = 5)
    (names : (row L w).image f = univ.erase w) (pos : ∀ x, 0 < (L x).card)
    (i : z ∈ row L w) (j : y ∈ row L w) (m : f y ∈ L z) :
    PairShape (exchange A (row L w) L f) (row L w) y := by
  let Y := exchange A (row L w) L f
  have thin := h.exchange_thin five names
  have ind := exchange_ind A (row L w) L f
  have cross (x) (u : x ∉ row L w) : (neighborsIn Y (row L w) x).Nonempty := by
    apply card_pos.mp
    rw [exchange_labels (A := A) five names u]
    exact pos x
  obtain ⟨lo,cut⟩ := short_degree thin ind five cross j
  have sub : neighborsIn Y univ y ⊆ (row L (f y)).erase z := by
    intro x t
    obtain ⟨out,v⟩ := (exchange_center (A := A) (L := L) (f := f) j).mp (mem_neighbors.mp t).2
    exact mem_erase.mpr ⟨fun e => out (e.symm ▸ i),mem_filter.mpr ⟨mem_univ _,v⟩⟩
  have count := card_le_card sub
  have member : z ∈ row L (f y) := mem_filter.mpr ⟨mem_univ _,m⟩
  rw [card_erase_of_mem member] at count
  have := h.thin.cap _ (subset_univ _) (h.row_ind (f y))
  change 7 ≤ (neighborsIn Y univ y).card at lo
  exact (cut (by change (neighborsIn Y univ y).card = 7; omega)).pair_shape thin ind five cross j

theorem Rows.opposite_pockets (h : Rows A L) (five : (row L w).card = 5)
    (cross : ∀ x, x ∉ row L w → (neighborsIn A (row L w) x).Nonempty)
    (pos : ∀ x, 0 < (L x).card) :
    ∃ (G : SimpleGraph (Fin 34)) (x : Fin 34),
      PairShape G (row L w) x ∧ SmallPocketCut G (row L w) x := by
  obtain ⟨f,names⟩ := name_centers five w
  obtain ⟨z,i,y,j,m,ne⟩ := h.second_mark five names
  let Y := exchange A (row L w) L f
  have p := h.first_cut five cross i m ne
  have q := h.second_cut five names pos i j m
  have dis : Disjoint (neighborsIn A univ z) (neighborsIn Y univ y) := by
    apply disjoint_left.mpr
    intro x u v
    have mark := ((exchange_center (A := A) (L := L) (f := f) j).mp (mem_neighbors.mp v).2).2
    exact disjoint_left.mp (h.apart z x (mem_neighbors.mp u).2) m mark
  have cap (x) (out : x ∉ row L w) :
      (neighborsIn A univ x).card + (neighborsIn Y (row L w) x).card ≤ 9 := by
    rw [exchange_labels (A := A) five names out]
    exact h.degree x
  rcases one_small_cut p q (fun _ u _ v => exchange_out u v) dis cap with a|b
  · exact ⟨A,z,p,a⟩
  exact ⟨Y,y,q,b⟩

end Erdos151.Frozen
