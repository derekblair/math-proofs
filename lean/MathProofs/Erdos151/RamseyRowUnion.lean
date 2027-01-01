import MathProofs.Erdos151.RamseyTripleSpare
import MathProofs.Erdos151.RamseySlopeNine
import MathProofs.Erdos151.RamseyLinks

/-! Two rows of length at most seven meeting in four places leave
a restoration of order 28. Only the six exclusive entries can
contribute edges inside their union. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}
  {X : Point → Finset Point}

theorem common_isolated (h : Rows A L) {x : Point} (i : x ∈ row L a ∩ row L b) :
    Disjoint (row L a ∪ row L b) (neighborsIn A univ x) := by
  apply disjoint_left.mpr
  intro y j u
  obtain ⟨l,r⟩ := mem_inter.mp i
  have e := (mem_neighbors.mp u).2
  rcases mem_union.mp j with m|m
  · exact h.row_ind a l m e
  exact h.row_ind b r m e

theorem exclusive_mass (h : Rows A L) (a b : Fin 6) :
    mass A (row L a ∪ row L b) = mass A ((row L a ∪ row L b) \ (row L a ∩ row L b)) := by
  let U := row L a ∪ row L b
  let C := row L a ∩ row L b
  have sub : C ⊆ U := fun _ i => mem_union_left _ (mem_inter.mp i).1
  have none : links A C U = 0 := by
    apply sum_eq_zero
    intro x i
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y j
    obtain ⟨m,e⟩ := mem_neighbors.mp j
    exact disjoint_left.mp (common_isolated h i) m (mem_neighbors.mpr ⟨mem_univ _,e⟩)
  have dis : Disjoint (U \ C) C := sdiff_disjoint
  have total := links_add (G := A) (U := U) dis
  have rest := links_split (G := A) (U := U \ C) dis
  rw [sdiff_union_of_subset sub,none,links_self] at total
  rw [sdiff_union_of_subset sub,links_self,links_flip A _ C] at rest
  have edge := links_mono (G := A) (U := C) (show U \ C ⊆ U from sdiff_subset)
  rw [links_flip A _ C,links_flip A U C,none] at edge
  change mass A U = mass A (U \ C)
  omega

private theorem union_mass (h : Rows A L)
    (ten : (row L a ∪ row L b).card = 10) (four : (row L a ∩ row L b).card = 4) :
    mass A (row L a ∪ row L b) ≤ 18 := by
  let U := row L a ∪ row L b
  let C := row L a ∩ row L b
  have sub : C ⊆ U := fun _ i => mem_union_left _ (mem_inter.mp i).1
  have six : (U \ C).card = 6 := by
    rw [card_sdiff_of_subset sub,show U.card = 10 from ten,show C.card = 4 from four]
  have few := Thin.six_mass (h.thin.restrict (subset_univ (U \ C))).tf six
  rw [exclusive_mass h]
  exact few

theorem row_complement (L : Point → Label) (a b : Fin 6) :
    Frozen.inside L (univ \ {a,b}) = univ \ (row L a ∪ row L b) := by
  ext x
  rw [mem_inside,mem_sdiff,mem_union]
  simp only [row,mem_filter,mem_univ,true_and]
  constructor
  · intro sub hit
    rcases hit with i|j
    · exact (mem_sdiff.mp (sub i)).2 (mem_insert_self _ _)
    exact (mem_sdiff.mp (sub j)).2 (by simp)
  intro miss z i
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl)
  · exact miss (.inl i)
  exact miss (.inr i)

set_option synthInstance.maxSize 2048 in
theorem ten_cut (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (ne : a ≠ b)
    (left : (row L a).card ≤ 7) (right : (row L b).card ≤ 7)
    (many : 4 ≤ (row L a ∩ row L b).card) :
    (row L a ∪ row L b).card = 10 ∧ mass r.graph (row L a ∪ row L b) ≤ 18 ∧
      186 ≤ mass r.graph (univ \ (row L a ∪ row L b)) +
        2 * ∑ x ∈ univ \ (row L a ∪ row L b), (L x).card := by
  have n : (univ \ ({a,b} : Label)).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair_eq_two_iff.mpr ne]
  have cut := rebuild_thin_inside ok r (univ \ {a,b})
  rw [n] at cut
  have hi := cut.excludes ((active_inputs (V := World)).eight29 _)
  have eq : (lifted L (univ \ {a,b})).card + (row L a ∪ row L b).card = 38 := by
    rw [lifted,card_union_of_disjoint lifted_disjoint,card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ mark_injective,n,row_complement,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin]
    have := card_union_add_card_inter (row L a) (row L b)
    omega
  have := card_union_add_card_inter (row L a) (row L b)
  have ten : (row L a ∪ row L b).card = 10 := by omega
  have floor := (active_inputs (V := World)).at28 cut (by omega)
  rw [rebuild_mass_inside,row_complement] at floor
  exact ⟨ten,union_mass (of_layer r ok) ten (by omega),floor⟩

end Erdos151.MarkSums.TripleBlocks
