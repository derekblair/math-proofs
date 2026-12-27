import MathProofs.Erdos151.RamseyTripleDegreeSum
import MathProofs.Erdos151.RamseyTripleContacts

/-! In the graph on five triples a double misses an endpoint
of every edge. Use the degree bound at those missed endpoints. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleWalks

variable {A : SimpleGraph Point} {T D : Finset Point} {k : ℕ}

theorem missed_ends (tf : TriangleFreeOn A univ)
    (deg : ∀ x ∈ T, (neighborsIn A T x).card ≤ k) (z : Point) :
    mass A T ≤ 2*((T.card - (neighborsIn A T z).card)*k) := by
  let B := neighborsIn A T z
  have sub : B ⊆ T := filter_subset _ _
  have ind : Independent A B :=
    (neighbors_independent tf (mem_univ z)).subset (filter_subset_filter _ (subset_univ T))
  have dis : Disjoint (T \ B) B := sdiff_disjoint
  have pay := sum_le_sum (s := T \ B) fun x i => deg x (mem_sdiff.mp i).1
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub] at pay
  change links A (T \ B) T ≤ _ at pay
  have a := links_join (G := A) dis
  have b := links_split (G := A) (U := T \ B) dis
  rw [sdiff_union_of_subset sub] at a
  rw [sdiff_union_of_subset sub,links_self] at b
  have zero : mass A B = 0 := links_independent ind
  change mass A T ≤ 2*((T.card - B.card)*k)
  omega

theorem five_edges (tf : TriangleFreeOn A univ) (five : T.card = 5)
    (edge : ∀ x ∈ T, ∀ y ∈ T, A.Adj x y →
      (neighborsIn A T x).card + (neighborsIn A T y).card ≤ 3) :
    mass A T ≤ 6 ∧ ∀ z, 4*(neighborsIn A T z).card + mass A T ≤ 20 := by
  have bound := degree_sum (A := A) (k := 3) (Subset.refl T) (by simp)
    (by omega) (by omega) edge
  rw [links_self,five] at bound
  obtain ⟨_,even⟩ := mass_even A T
  have deg (x) (i : x ∈ T) : (neighborsIn A T x).card ≤ 2 := by
    by_contra! many
    obtain ⟨y,j⟩ := card_pos.mp (show 0 < (neighborsIn A T x).card by omega)
    have := card_pos.mpr (show (neighborsIn A T y).Nonempty from
      ⟨x,mem_neighbors.mpr ⟨i,(mem_neighbors.mp j).2.symm⟩⟩)
    have := edge x i y (mem_neighbors.mp j).1 (mem_neighbors.mp j).2
    omega
  refine ⟨by omega,fun z => ?_⟩
  have := missed_ends tf deg z
  have := card_le_card (show neighborsIn A T z ⊆ T from filter_subset _ _)
  omega

theorem adjacent_doubles (tf : TriangleFreeOn A univ) (two : D.card = 2)
    (edge : mass A D ≠ 0) (T : Finset Point) : links A T D ≤ T.card := by
  have each (x) (_ : x ∈ T) : (neighborsIn A D x).card ≤ 1 := by
    by_contra! many
    have eq := eq_of_subset_of_card_le (show neighborsIn A D x ⊆ D from filter_subset _ _) (by omega)
    have ind : Independent A (neighborsIn A D x) :=
      (neighbors_independent tf (mem_univ x)).subset (filter_subset_filter _ (subset_univ D))
    rw [eq] at ind
    exact edge (links_independent ind)
  simpa only [links,sum_const,smul_eq_mul,mul_one] using sum_le_sum each

end Erdos151.MarkSums.TripleWalks
