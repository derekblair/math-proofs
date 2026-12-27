import MathProofs.Erdos151.RamseyPocketTraces

/-! A triangle-free seven with cap three and at most six edges
has adjacent leaves. Each leaf needs contacts with both of the
two marked pairs in a 2,2,1 split. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen.PocketTriple

variable {A : SimpleGraph (Fin 34)} {D Z U T : Finset (Fin 34)} {z x : Fin 34}

private theorem two_in_five (h : Thin A U 2) (size : U.card = 5) (i : x ∈ U) :
    2 ≤ (neighborsIn A U x).card := by
  have small := (edge_bounds 1 (by decide) (h.away i)).1
  change (dual A U x).card < 3 at small
  have := dual_size (G := A) i
  omega

/-- After deleting a leaf and its neighbor the other five have
cap two. None of these five can be another leaf. -/
theorem adjacent_leaves (h : Thin A T 3) (size : T.card = 7) (few : mass A T ≤ 12) :
    ∃ x ∈ T, ∃ y ∈ T, A.Adj x y ∧
      (neighborsIn A T x).card ≤ 1 ∧ (neighborsIn A T y).card ≤ 1 := by
  obtain ⟨x,i,low⟩ : ∃ x ∈ T, (neighborsIn A T x).card ≤ 1 := by
    by_contra! all
    have total := sum_le_sum (s := T) fun v j =>
      (show 2 ≤ (neighborsIn A T v).card by have := all v j; omega)
    rw [sum_const,smul_eq_mul,size] at total
    unfold mass at few
    omega
  have cut := h.away i
  have small := (edge_bounds 2 (by decide) cut).1
  change (dual A T x).card < 6 at small
  have := dual_size (G := A) i
  have five : (dual A T x).card = 5 := by omega
  obtain ⟨y,e⟩ := card_eq_one.mp (show (neighborsIn A T x).card = 1 by omega)
  obtain ⟨j,adj⟩ := mem_neighbors.mp (show y ∈ neighborsIn A T x by rw [e]; simp)
  refine ⟨x,i,y,j,adj,low,?_⟩
  by_contra! high
  have each (v) (k : v ∈ T.erase x) : 2 ≤ (neighborsIn A T v).card := by
    obtain ⟨ne,u⟩ := mem_erase.mp k
    by_cases a : A.Adj x v
    · have hit : v ∈ neighborsIn A T x := mem_neighbors.mpr ⟨u,a⟩
      rw [e] at hit
      have eq : v = y := mem_singleton.mp hit
      rw [eq]
      omega
    exact (two_in_five cut five (mem_dual.mpr ⟨u,ne,a⟩)).trans
      (card_le_card (filter_subset_filter _ sdiff_subset))
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_erase_of_mem i,size] at total
  unfold mass at few
  rw [← add_sum_erase T _ i,e,card_singleton] at few
  omega

/-- Unmarked vertices missing both neighbors of z have cap two.
When those neighbors make at most two contacts this forces five
misses, all with internal degree at least two. -/
theorem double_contact (p : PocketTriple A D Z) (q : PocketTraces A D Z)
    (sub : T ⊆ D) (seven : T.card = 7) (free : ∀ x ∈ T, ∀ y ∈ Z, ¬ A.Adj x y)
    (i : z ∈ Z) (two : (neighborsIn A D z).card = 2) :
    2 ≤ links A (neighborsIn A D z) T ∧
    (links A (neighborsIn A D z) T ≤ 2 →
      ∀ x ∈ T, (neighborsIn A T x).card ≤ 1 → reaches A D x z) := by
  let U := neighborsIn A D z
  let H := T \ U.biUnion (neighborsIn A T)
  have left : H ⊆ T := sdiff_subset
  have right : U ⊆ D := filter_subset _ _
  have cut : Thin A (H ∪ U) 4 := by
    have cap := p.missed (union_subset (left.trans sub) right) (erase_subset z Z) (by
      intro x j y k e
      obtain ⟨ne,u⟩ := mem_erase.mp k
      rcases mem_union.mp j with l|r
      · exact free x (left l) y u e
      exact disjoint_left.mp (q.separate u i ne) (mem_neighbors.mpr ⟨right r,e.symm⟩) r)
    rw [card_erase_of_mem i,p.three] at cap
    exact cap
  have dis : Disjoint H U := disjoint_left.mpr fun _ j k =>
    free _ (left j) z i (mem_neighbors.mp k).2.symm
  have ind : Independent A U := (neighbors_independent p.thin.tf
    (mem_union_right _ i)).subset (filter_subset_filter _ subset_union_left)
  have low : Thin A H 2 := by
    refine ⟨(cut.restrict subset_union_left).tf,?_⟩
    intro S inc good
    have both : Independent A (S ∪ U) := by
      apply good.combine ind
      intro x j y k e
      exact (mem_sdiff.mp (inc j)).2 (mem_biUnion.mpr ⟨y,k,mem_neighbors.mpr ⟨left (inc j),e.symm⟩⟩)
    have cap := cut.cap _ (union_subset_union inc (Subset.refl U)) both
    rw [card_union_of_disjoint (dis.mono_left inc),show U.card = 2 from two] at cap
    omega
  have upper := (edge_bounds 2 (by decide) low).1
  change H.card < 6 at upper
  have count : 7 ≤ H.card + links A U T := by
    have inc : U.biUnion (neighborsIn A T) ⊆ T := by
      intro x j
      obtain ⟨_,_,k⟩ := mem_biUnion.mp j
      exact (mem_neighbors.mp k).1
    have sz : H.card + (U.biUnion (neighborsIn A T)).card = 7 :=
      (card_sdiff_add_card_eq_card inc).trans seven
    have : (U.biUnion (neighborsIn A T)).card ≤ links A U T := card_biUnion_le
    omega
  refine ⟨by omega,?_⟩
  intro few x j leaf
  have five : H.card = 5 := by omega
  by_contra no
  have hit : x ∈ H := by
    refine mem_sdiff.mpr ⟨j,?_⟩
    intro k
    obtain ⟨y,m,n⟩ := mem_biUnion.mp k
    exact no ⟨y,m,(mem_neighbors.mp n).2.symm⟩
  have := (two_in_five low five hit).trans (card_le_card (filter_subset_filter _ left))
  omega

end Erdos151.Frozen.PocketTriple
