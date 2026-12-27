import MathProofs.Erdos151.RamseyPocketTriple

/-! If two pair vertices use at most two contacts altogether,
charge their neighbors last. A cap-four deletion pays for the
contacts from the remaining marked vertices to the unmarked set. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen.PocketTriple

variable {A : SimpleGraph (Fin 34)} {D Z R : Finset (Fin 34)} {z : Fin 34}

private theorem remove_cost (p : PocketTriple A D Z) (sub : R ⊆ D) :
    mass A (D \ R) + 4*R.card ≤ mass A D + R.card*(R.card-1) := by
  have each (x) (i : x ∈ R) : (neighborsIn A R x).card ≤ R.card-1 := by
    rw [← card_erase_of_mem i]
    apply card_le_card
    intro y j
    exact mem_erase.mpr ⟨(mem_neighbors.mp j).2.ne.symm,(mem_neighbors.mp j).1⟩
  have high := sum_le_sum each
  rw [sum_const,smul_eq_mul] at high
  change mass A R ≤ _ at high
  have dis : Disjoint (D \ R) R := sdiff_disjoint
  have split := links_split (G := A) (U := R) dis
  rw [sdiff_union_of_subset sub,links_flip A R (D \ R),links_self] at split
  have part := links_join (G := A) dis
  rw [sdiff_union_of_subset sub] at part
  have := p.min_links sub
  omega

private theorem small_counts {r u t c x y m : ℕ} (few : r ≤ 2) (bound : u ≤ 4)
    (size : t+u+r = 12) (high : t ≤ 8) (cost : r+u ≤ y) (five : y ≤ 5)
    (rest : t < cutoff (4-u) + c)
    (floor : 2 * edgeFloor 3 t ≤ m)
    (pay : m + 2*c + 4*r ≤ x + r*(r-1)) : 48 ≤ x + 4*y := by
  have cases : (u = 2 ∧ t < 6+c) ∨ (u = 3 ∧ t < 3+c) ∨ (u = 4 ∧ t < 1+c) := by
    have lo : 2 ≤ u := by omega
    interval_cases u
    · exact .inl ⟨rfl,rest⟩
    · exact .inr (.inl ⟨rfl,rest⟩)
    exact .inr (.inr ⟨rfl,rest⟩)
  have low : (t = 7 ∧ 12 ≤ m) ∨ (t = 8 ∧ 20 ≤ m) := by
    have lo : 7 ≤ t := by omega
    interval_cases t
    · exact .inl ⟨rfl,floor⟩
    exact .inr ⟨rfl,floor⟩
  interval_cases r <;> norm_num at pay <;> omega

theorem concentrated (p : PocketTriple A D Z) (i : z ∈ Z)
    (few : links A (Z.erase z) D ≤ 2) (five : links A Z D ≤ 5) :
    48 ≤ mass A D + 4*links A Z D := by
  let R := (Z.erase z).biUnion (neighborsIn A D)
  let U := neighborsIn A (D \ R) z
  let T := (D \ R) \ U
  have sub : R ⊆ D := by
    intro x j
    obtain ⟨_,_,m⟩ := mem_biUnion.mp j
    exact (mem_neighbors.mp m).1
  have avoid (x) (j : x ∈ D \ R) (y) (k : y ∈ Z.erase z) : ¬ A.Adj x y :=
    fun e => (mem_sdiff.mp j).2 (mem_biUnion.mpr ⟨y,k,mem_neighbors.mpr ⟨(mem_sdiff.mp j).1,e.symm⟩⟩)
  have four : Thin A (D \ R) 4 := by
    have h := p.missed sdiff_subset (erase_subset z Z) avoid
    rw [card_erase_of_mem i,p.three] at h
    exact h
  have inc : U ⊆ D \ R := filter_subset _ _
  have ind : Independent A U :=
    (neighbors_independent p.thin.tf (mem_union_right _ i)).subset
      (filter_subset_filter _ (sdiff_subset.trans subset_union_left))
  have cap : Thin A T 3 := by
    have h := p.missed (show T ⊆ D from sdiff_subset.trans sdiff_subset) (Subset.refl Z) (by
      intro x j y k e
      obtain ⟨a,b⟩ := mem_sdiff.mp j
      by_cases eq : y = z
      · subst y
        exact b (mem_neighbors.mpr ⟨a,e.symm⟩)
      exact avoid x a y (mem_erase.mpr ⟨eq,k⟩) e)
    rw [p.three] at h
    exact h
  have size : T.card + U.card + R.card = 12 := by
    unfold T
    rw [card_sdiff_add_card_eq_card inc,card_sdiff_add_card_eq_card sub,p.size]
  have cost : R.card ≤ links A (Z.erase z) D := card_biUnion_le
  have total : R.card + U.card ≤ links A Z D := by
    have le : U.card ≤ (neighborsIn A D z).card :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    unfold links at cost ⊢
    rw [← add_sum_erase Z _ i]
    omega
  obtain ⟨high,floor⟩ := edge_bounds 3 (by decide) cap
  change T.card < 9 at high
  have rest := four.outside_incidence (by decide) inc (Subset.refl U) ind
  change T.card < cutoff (4-U.card) + links A U T at rest
  have part := links_join (G := A) (show Disjoint T U from sdiff_disjoint)
  rw [show T ∪ U = D \ R from sdiff_union_of_subset inc,links_flip A T U,
    ← links_self A U,links_independent ind] at part
  have pay := p.remove_cost sub
  exact small_counts (cost.trans few) (four.cap U inc ind) size (by omega) total five
    rest floor (by omega)

end Erdos151.Frozen.PocketTriple
