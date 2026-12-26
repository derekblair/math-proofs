import MathProofs.Erdos151.RamseyFiveLoad

/-! A pair of low degrees bounds the number of common neighbors.
In a residual of order 34 this controls the edges between three
vertices of degree at most six and four of degree at most seven. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.LowPairs

variable {A : SimpleGraph Point} {D : Finset Point} {a b c : Point}

/-- Removing two closed neighborhoods leaves at most 22 vertices.
For an adjacent pair the common neighborhood is empty. -/
theorem common (h : Thin A univ 8) (ne : a ≠ b)
    {i j : ℕ} (da : (neighborsIn A univ a).card ≤ i)
    (db : (neighborsIn A univ b).card ≤ j) (big : 10 ≤ i+j) :
    (label A univ a b).card + 10 ≤ i+j := by
  by_cases e : A.Adj a b
  · have no : label A univ a b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z m
      obtain ⟨p,u,v⟩ := mem_label.mp m
      exact h.tf (mem_univ _) (mem_univ _) p e u v
    rwa [no,card_empty,zero_add]
  have m : b ∈ dual A univ a := mem_dual.mpr ⟨mem_univ _,ne.symm,e⟩
  have n := h.second_bound (k := 6) (mem_univ a) m (active_inputs (V := Point)).seven23
  rw [card_univ,Fintype.card_fin] at n
  omega

open Heavy

/-- Restrict both ends in the triangle-free product bound. -/
theorem square (tf : TriangleFreeOn A univ) (w : Point → ℕ) (U : Finset Point) :
    2 * total A w U U ≤ (∑ x ∈ U, w x)^2 := by
  let v := fun x => if x ∈ U then w x else 0
  have eq (x) (m : x ∈ U) : v x = w x := if_pos m
  have no (x) (m : x ∉ U) : v x = 0 := if_neg m
  have size : ∑ x ∈ U, w x = ∑ x, v x := by
    rw [← sum_congr rfl eq]
    exact sum_subset (subset_univ _) fun x _ n => no x n
  have same : total A w U U = weighted A v := by
    have row (x) (m : x ∈ U) :
        w x * load A w U x = ∑ y ∈ neighborsIn A univ x, v x * v y := by
      rw [eq x m,← mul_sum]
      congr 1
      unfold load
      have each (y) (i : y ∈ neighborsIn A U x) : v y = w y :=
        eq y (mem_neighbors.mp i).1
      rw [← sum_congr rfl each]
      apply sum_subset (filter_subset_filter _ (subset_univ _))
      intro y i n
      exact no y fun j => n (mem_neighbors.mpr ⟨j,(mem_neighbors.mp i).2⟩)
    unfold total weighted
    rw [sum_congr rfl row]
    apply sum_subset (subset_univ _)
    intro x _ n
    simp only [no x n,zero_mul,sum_const_zero]
  rw [size,same]
  exact weighted_bound tf v

theorem unit_total {w : Point → ℕ} (one : ∀ x ∈ D, w x = 1) :
    total A w D D = mass A D := by
  unfold total mass
  apply sum_congr rfl
  intro x i
  rw [one x i,one_mul,load,sum_congr rfl
    (fun y m => one y (mem_neighbors.mp m).1),sum_const,smul_eq_mul,mul_one]

theorem mass_bound (tf : TriangleFreeOn A univ) (U : Finset Point) :
    2 * mass A U ≤ U.card^2 := by
  have t := square tf (fun _ => 1) U
  rw [unit_total (w := fun _ => 1) (D := U) (fun _ _ => rfl),
    sum_const,smul_eq_mul,mul_one] at t
  exact t

/-- Three neighbors in a four-set leave room for only three edges.
Four neighbors force the set to be independent. -/
theorem four_cost (tf : TriangleFreeOn A univ) (n : D.card = 4) (x : Point) :
    4 * (neighborsIn A D x).card + mass A D ≤ 18 := by
  let B := neighborsIn A D x
  have sub : B ⊆ D := filter_subset _ _
  have count := card_le_card sub
  have cap := mass_bound tf D
  rw [n] at cap
  change 4 * B.card + mass A D ≤ 18
  by_cases low : B.card ≤ 2
  · omega
  have ind : Independent A B := (neighbors_independent tf (mem_univ x)).subset
    (filter_subset_filter _ (subset_univ _))
  have part := links_join (G := A) (show Disjoint (D \ B) B from sdiff_disjoint)
  rw [sdiff_union_of_subset sub,← links_self A B,links_independent ind] at part
  have other := mass_bound tf (D \ B)
  have cross := links_le_card A (D \ B) B
  rw [card_sdiff_of_subset sub,n] at other cross
  have choices : B.card = 3 ∨ B.card = 4 := by omega
  rcases choices with d|d <;> rw [d] at other cross <;> omega

private theorem apart (tf : TriangleFreeOn A univ) (edge : A.Adj a b) (D : Finset Point) :
    Disjoint (neighborsIn A D a) (neighborsIn A D b) :=
  disjoint_left.mpr fun z i j => tf (mem_univ _) (mem_univ _) (mem_univ z)
    edge (mem_neighbors.mp i).2 (mem_neighbors.mp j).2

private theorem adjacent (tf : TriangleFreeOn A univ) (n : D.card = 4) (edge : A.Adj a b) :
    (neighborsIn A D a).card + (neighborsIn A D b).card ≤ 4 := by
  rw [← card_union_of_disjoint (apart tf edge D)]
  exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans n.le

private theorem two (h : Thin A univ 8) (n : D.card = 4) (ne : a ≠ b)
    (da : (neighborsIn A univ a).card ≤ 6) (db : (neighborsIn A univ b).card ≤ 6) :
    (neighborsIn A D a).card + (neighborsIn A D b).card ≤ 6 := by
  have sub : neighborsIn A D a ∩ neighborsIn A D b ⊆ label A univ a b :=
    fun _ m => mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp (mem_inter.mp m).1).2,
      (mem_neighbors.mp (mem_inter.mp m).2).2⟩
  have both : neighborsIn A D a ∪ neighborsIn A D b ⊆ D :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have := LowPairs.common h ne da db (by decide)
  have := card_le_card sub
  have := card_le_card both
  have := card_union_add_card_inter (neighborsIn A D a) (neighborsIn A D b)
  omega

set_option maxHeartbeats 800000 in
/-- When the three low vertices form a path a-b-c, its ends already
share b. If they also share a vertex of D and all of D is covered,
that vertex has at most one neighbor within D. -/
theorem path_cost (h : Thin A univ 8) (n : D.card = 4)
    (da : (neighborsIn A univ a).card ≤ 6) (db : (neighborsIn A univ b).card ≤ 6)
    (dc : (neighborsIn A univ c).card ≤ 6)
    (low : ∀ v ∈ D, (neighborsIn A univ v).card ≤ 7)
    (oa : a ∉ D) (ob : b ∉ D) (oc : c ∉ D)
    (ac : a ≠ c) (ab : A.Adj a b) (bc : A.Adj b c) :
    4 * ((neighborsIn A D a).card + (neighborsIn A D b).card +
      (neighborsIn A D c).card) + mass A D ≤ 26 := by
  let X := neighborsIn A D a
  let Y := neighborsIn A D b
  let Z := neighborsIn A D c
  have overlap : insert b (X ∩ Z) ⊆ label A univ a c := by
    intro v i
    rcases mem_insert.mp i with rfl|m
    · exact mem_label.mpr ⟨mem_univ _,ab,bc.symm⟩
    exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp (mem_inter.mp m).1).2,
      (mem_neighbors.mp (mem_inter.mp m).2).2⟩
  have one := card_le_card overlap
  rw [card_insert_of_notMem (show b ∉ X ∩ Z from
    fun m => ob (mem_neighbors.mp (mem_inter.mp m).1).1)] at one
  have := LowPairs.common h ac da dc (by decide)
  have cover : (X ∪ Z) ∪ Y ⊆ D :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have dis : Disjoint (X ∪ Z) Y :=
    disjoint_union_left.mpr ⟨apart h.tf ab D,apart h.tf bc.symm D⟩
  have size := card_le_card cover
  have eq := card_union_of_disjoint dis
  have count := card_union_add_card_inter X Z
  have bound := mass_bound h.tf D
  rw [n] at bound
  change 4 * (X.card + Y.card + Z.card) + mass A D ≤ 26
  by_contra! big
  have allD := eq_of_subset_of_card_le cover (by omega)
  obtain ⟨v,m⟩ := card_pos.mp (show 0 < (X ∩ Z).card by omega)
  obtain ⟨dv,av⟩ := mem_neighbors.mp (mem_inter.mp m).1
  have cv := (mem_neighbors.mp (mem_inter.mp m).2).2
  have back : insert a (insert c (neighborsIn A D v)) ⊆ label A univ b v := by
    intro u j
    rcases mem_insert.mp j with rfl|k
    · exact mem_label.mpr ⟨mem_univ _,ab.symm,av.symm⟩
    rcases mem_insert.mp k with rfl|i
    · exact mem_label.mpr ⟨mem_univ _,bc,cv.symm⟩
    obtain ⟨w,e⟩ := mem_neighbors.mp i
    rw [← allD] at w
    rcases mem_union.mp w with l|r
    · rcases mem_union.mp l with x|z
      · exact (h.tf (mem_univ _) (mem_univ _) (mem_univ _) av (mem_neighbors.mp x).2 e).elim
      exact (h.tf (mem_univ _) (mem_univ _) (mem_univ _) cv (mem_neighbors.mp z).2 e).elim
    exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp r).2,e⟩
  have pairs := LowPairs.common h (show b ≠ v from fun e => ob (e.symm ▸ dv)) db (low v dv) (by decide)
  have card := card_le_card back
  have ua : a ∉ insert c (neighborsIn A D v) := fun k =>
    (mem_insert.mp k).elim ac (fun r => oa (mem_neighbors.mp r).1)
  have uc : c ∉ neighborsIn A D v := fun k => oc (mem_neighbors.mp k).1
  rw [card_insert_of_notMem ua,card_insert_of_notMem uc] at card
  have rest := mass_bound h.tf (D.erase v)
  rw [card_erase_of_mem dv,n] at rest
  have := mass_erase A dv
  omega

set_option maxHeartbeats 1200000 in
/-- Give weight two to the three distinguished vertices and weight
one to the four others. Count every product in both directions. -/
theorem three_cost (h : Thin A univ 8) (n : D.card = 4)
    (da : (neighborsIn A univ a).card ≤ 6) (db : (neighborsIn A univ b).card ≤ 6)
    (dc : (neighborsIn A univ c).card ≤ 6)
    (low : ∀ v ∈ D, (neighborsIn A univ v).card ≤ 7)
    (oa : a ∉ D) (ob : b ∉ D) (oc : c ∉ D) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    mass A D + 4 * ((neighborsIn A D a).card + (neighborsIn A D b).card +
      (neighborsIn A D c).card) + 4 * ((if A.Adj a b then 2 else 0) +
      (if A.Adj a c then 2 else 0) + (if A.Adj b c then 2 else 0)) ≤ 42 := by
  have fa := four_cost h.tf n a
  have fb := four_cost h.tf n b
  have fc := four_cost h.tf n c
  by_cases x : A.Adj a b
  · rw [if_pos x]
    by_cases y : A.Adj a c
    · have no := h.tf (mem_univ _) (mem_univ _) (mem_univ _) x y
      rw [if_pos y,if_neg no]
      have := path_cost h n db da dc low ob oa oc bc x.symm y
      omega
    rw [if_neg y]
    by_cases z : A.Adj b c
    · rw [if_pos z]
      have := path_cost h n da db dc low oa ob oc ac x z
      omega
    rw [if_neg z]
    have := adjacent h.tf n x
    omega
  rw [if_neg x]
  by_cases y : A.Adj a c
  · rw [if_pos y]
    by_cases z : A.Adj b c
    · rw [if_pos z]
      have := path_cost h n da dc db low oa oc ob ab y z.symm
      omega
    rw [if_neg z]
    have := adjacent h.tf n y
    omega
  rw [if_neg y]
  by_cases z : A.Adj b c
  · rw [if_pos z]
    have := adjacent h.tf n z
    omega
  rw [if_neg z]
  have := two h n ab da db
  have := two h n ac da dc
  have := two h n bc db dc
  omega

end Erdos151.MarkSums.LowPairs
