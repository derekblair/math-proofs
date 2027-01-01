import MathProofs.Erdos151.RamseyFiveTripleWeight

/-! Five triples and one double. At ordered weight 28 the two
matching edges and the double's three contacts leave at most
three positive entries in every row. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five128
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {T : Finset Point}

private theorem matching (tf : TriangleFreeOn A univ) (five : T.card = 5)
    (deg : ∀ y ∈ T, (neighborsIn A T y).card ≤ 1) (z : Point)
    (heavy : 28 ≤ 4*(mass A T + (neighborsIn A T z).card)) :
    mass A T = 4 ∧ (neighborsIn A T z).card = 3 := by
  have bound := sum_le_sum deg
  rw [sum_const,smul_eq_mul,five] at bound
  change mass A T ≤ 5*1 at bound
  obtain ⟨_,even⟩ := mass_even A T
  have := TripleWalks.missed_ends tf deg z
  have := card_le_card (show neighborsIn A T z ⊆ T from filter_subset _ _)
  omega

private theorem three_entries (five : T.card = 5)
    (deg : ∀ y ∈ T, (neighborsIn A T y).card ≤ 1) (four : mass A T = 4)
    {z : Point} (three : (neighborsIn A T z).card = 3)
    {B : Finset Point} (sub : B ⊆ insert z T) (ind : Independent A B) :
    B.card ≤ 3 := by
  by_cases i : z ∈ B
  · have dis : Disjoint B (neighborsIn A T z) :=
      disjoint_left.mpr fun y j k => ind i j (mem_neighbors.mp k).2
    have inc : B ∪ neighborsIn A T z ⊆ insert z T :=
      union_subset sub (fun _ j => mem_insert_of_mem (mem_neighbors.mp j).1)
    have bound := card_le_card inc
    rw [card_union_of_disjoint dis,three] at bound
    have := card_insert_le z T
    omega
  have inc : B ⊆ T := by
    intro y j
    exact (mem_insert.mp (sub j)).resolve_left (by rintro rfl; exact i j)
  have pay := sum_le_sum (s := T \ B) fun y j => deg y (mem_sdiff.mp j).1
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset inc,five,mul_one] at pay
  change links A (T \ B) T ≤ 5 - B.card at pay
  have dis : Disjoint (T \ B) B := sdiff_disjoint
  have a := links_join (G := A) dis
  have b := links_split (G := A) (U := T \ B) dis
  rw [sdiff_union_of_subset inc] at a
  rw [sdiff_union_of_subset inc,links_self] at b
  have zero : mass A B = 0 := links_independent ind
  omega

theorem short_rows (h : Rows A L) (t : (blank L).card = 5) (p : (once L).card = 23)
    (s : (∑ z, (L z).card) = 40) (small : ∀ z, (L z).card ≤ 3)
    (need : 28 + 2*blankLoad A L ≤ weighted A (fun z => extra (L z).card)) :
    weighted A (fun z => extra (L z).card) ≤ 28 ∧ ∀ a, (row L a).card ≤ 7 := by
  have cap := (five_weight h small s (.inl ⟨t,p⟩)).1 t
  have deg := light_degree h (by omega) (by omega) (by omega)
  let U := supportOf fun y => extra (L y).card
  let T := triples L
  have sub : T ⊆ U := triple_support L
  have five : T.card = 5 := by unfold T; have := count_triples small; omega
  have size : U.card = 34 - ((blank L).card + (once L).card) := LowPairs.extra_support L
  rw [t,p] at size
  have one : (U \ T).card = 1 := by rw [card_sdiff_of_subset sub,size,five]
  obtain ⟨z,eq⟩ := card_eq_one.mp one
  have allU : insert z T = U := by
    have join := sdiff_union_of_subset sub
    rw [eq] at join
    exact Eq.trans (show insert z T = {z} ∪ T by ext; simp) join
  have split := TripleWalks.split_weight (w := fun y => extra (L y).card) A sub
    (triple_shape small)
  have part := links_split (G := A) (U := T) (show Disjoint (U \ T) T from sdiff_disjoint)
  rw [sdiff_union_of_subset sub,links_self,eq,links_flip A T {z}] at part
  have single : links A {z} T = (neighborsIn A T z).card := by rw [links,sum_singleton]
  rw [single] at part
  have low := LowPairs.mass_bound h.thin.tf (U \ T)
  rw [one] at low
  change 2 * mass A (U \ T) ≤ 1 at low
  rw [Heavy.restrict_total,part] at split
  obtain ⟨four,three⟩ := matching h.thin.tf five deg z (by omega)
  refine ⟨by omega,?_⟩
  intro a
  have inc : row L a \ group L a ⊆ insert z T := by
    rw [allU]
    intro y j
    obtain ⟨m,out⟩ := mem_sdiff.mp j
    have k : a ∈ L y := (mem_filter.mp m).2
    refine mem_filter.mpr ⟨mem_univ _,show 0 < (L y).card - 1 from ?_⟩
    by_contra! few
    have same : {a} = L y := eq_of_subset_of_card_le (singleton_subset_iff.mpr k)
      (by rw [card_singleton]; omega)
    exact out (mem_filter.mpr ⟨mem_univ _,same.symm⟩)
  have := three_entries five deg four three inc ((h.row_ind a).subset sdiff_subset)
  have := h.private_cap a
  have group_sub : group L a ⊆ row L a := by
    intro y i
    exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp i).2]; simp⟩
  have := card_sdiff_add_card_eq_card group_sub
  omega

end Erdos151.MarkSums.Five128
