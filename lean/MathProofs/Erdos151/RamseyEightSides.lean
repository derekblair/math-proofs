import MathProofs.Erdos151.RamseyLowPairs

/-! A positive support of weight thirteen cannot have nine vertices
near the weighted triangle-free bound. A vertex seeing an entire side
forces every other vertex on its own side to miss several neighbors. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums

variable {A : SimpleGraph Point} {w : Point → ℕ}

namespace Heavy

private theorem side_margin {x y t : ℕ} (eq : x + y = 13)
    (hi : t ≤ x * y) (lo : 80 ≤ t + x * y) :
    4 ≤ x ∧ x * y + 1 < t + x := by
  have bound : x ≤ 13 := by omega
  interval_cases x <;> omega

/-- If a sees all of Y and Y has at least five vertices, every other
vertex of X misses at least w a of them by the common-neighbor bound. -/
private theorem missed_weight {X Y : Finset Point} {a v : Point}
    (h : Thin A univ 8) (cap : ∀ x ∈ supportOf w, w x ≤ 3)
    (deg : ∀ x ∈ supportOf w, (neighborsIn A univ x).card ≤ 8 - w x)
    (sx : X ⊆ supportOf w) (sy : Y ⊆ supportOf w)
    (ha : a ∈ X) (hv : v ∈ X) (ne : v ≠ a)
    (full : Y ⊆ neighborsIn A (supportOf w) a)
    (sub : neighborsIn A (supportOf w) v ⊆ Y) (many : 5 ≤ Y.card) :
    load A w (supportOf w) v + w a ≤ ∑ y ∈ Y, w y := by
  have both : neighborsIn A (supportOf w) v ⊆ label A univ v a := fun _ i =>
    mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp i).2,(mem_neighbors.mp (full (sub i))).2⟩
  have ca := cap a (sx ha)
  have cv := cap v (sx hv)
  have pos : 0 < w v := (mem_filter.mp (sx hv)).2
  have common := LowPairs.common h ne (deg v (sx hv)) (deg a (sx ha)) (by omega)
  have count := card_le_card both
  have size := card_sdiff_add_card_eq_card sub
  have weight := sum_sdiff (f := w) sub
  have low := sum_le_sum (s := Y \ neighborsIn A (supportOf w) v) fun y i =>
    (show 1 ≤ w y from (mem_filter.mp (sy (mem_sdiff.mp i).1)).2)
  rw [sum_const,smul_eq_mul,mul_one] at low
  unfold load
  omega

set_option maxHeartbeats 800000 in
theorem small_side {X Y : Finset Point}
    (h : Thin A univ 8) (cap : ∀ x ∈ supportOf w, w x ≤ 3)
    (deg : ∀ x ∈ supportOf w, (neighborsIn A univ x).card ≤ 8 - w x)
    (sx : X ⊆ supportOf w) (sy : Y ⊆ supportOf w)
    (sub : ∀ x ∈ X, neighborsIn A (supportOf w) x ⊆ Y)
    (eq : (∑ x ∈ X, w x) + (∑ y ∈ Y, w y) = 13)
    (near : 80 ≤ total A w (supportOf w) X + (∑ x ∈ X, w x) * ∑ y ∈ Y, w y) :
    Y.card ≤ 4 ∧ Independent A Y := by
  have upper (v) (i : v ∈ X) : load A w (supportOf w) v ≤ ∑ y ∈ Y, w y :=
    sum_le_sum_of_subset (sub v i)
  obtain ⟨four,margin⟩ := side_margin eq
    (max_cost (A := A) (w := w) (U := supportOf w) (X := X) (Y := Y) upper) near
  obtain ⟨a,ha,full⟩ := find_full sub
    (fun y j => show 0 < w y from (mem_filter.mp (sy j)).2) (by omega)
  refine ⟨?_,(neighbors_independent h.tf (mem_univ a)).subset
    (full.trans (filter_subset_filter _ (subset_univ _)))⟩
  by_contra! many
  have each (v) (i : v ∈ X) :
      w v * load A w (supportOf w) v + w v * w a ≤
        w v * (∑ y ∈ Y, w y) + if v = a then w v * w v else 0 := by
    by_cases ne : v = a
    · subst v
      rw [if_pos rfl]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (upper a ha)) _
    rw [if_neg ne,add_zero,← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (missed_weight h cap deg sx sy ha i ne full (sub v i) many)
  have loss := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',if_pos ha,← sum_mul,← sum_mul] at loss
  have price (x q : ℕ) (large : 4 ≤ x) (positive : 0 < q) (small : q ≤ 3) :
      x + q * q ≤ x * q + 1 := by
    interval_cases q <;> omega
  have := price _ _ four (mem_filter.mp (sx ha)).2 (cap a (sx ha))
  unfold total at margin
  omega

end Heavy

open Heavy

/-- At least forty weighted edges force at most four vertices on
each side of the split at a maximum-weight neighborhood. -/
theorem eight_sides (h : Thin A univ 8) (thirteen : (∑ x, w x) = 13)
    (large : 80 ≤ weighted A w) (cap : ∀ x ∈ supportOf w, w x ≤ 3)
    (deg : ∀ x ∈ supportOf w, (neighborsIn A univ x).card ≤ 8 - w x) :
    (supportOf w).card ≤ 8 := by
  let U := supportOf w
  have size : (∑ x ∈ U, w x) = 13 := by
    refine Eq.trans (sum_subset (subset_univ U) ?_) thirteen
    intro x _ n
    exact Nat.eq_zero_of_not_pos fun p => n (mem_filter.mpr ⟨mem_univ _,p⟩)
  have live : U.Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,sum_empty] at size
    omega
  rw [← restrict_total] at large
  change 80 ≤ total A w U U at large
  obtain ⟨v,_,mx⟩ := exists_max_image U (load A w U) live
  let B := neighborsIn A U v
  let C := U \ B
  have bu : B ⊆ U := filter_subset _ _
  have cu : C ⊆ U := sdiff_subset
  have eq : (∑ x ∈ C, w x) + (∑ x ∈ B, w x) = 13 := (sum_sdiff (f := w) bu).trans size
  have split : total A w U C + total A w U B = total A w U U :=
    sum_sdiff (f := fun x => w x * load A w U x) bu
  have ib : Independent A B := (neighbors_independent h.tf (mem_univ v)).subset
    (filter_subset_filter _ (subset_univ _))
  have bc (x) (i : x ∈ B) : neighborsIn A U x ⊆ C := fun y j =>
    mem_sdiff.mpr ⟨(mem_neighbors.mp j).1,fun k => ib i k (mem_neighbors.mp j).2⟩
  have highC : total A w U C ≤ (∑ x ∈ C, w x) * ∑ x ∈ B, w x :=
    max_cost (A := A) (w := w) (U := U) (X := C) (Y := B) (fun x i => mx x (cu i))
  have nearB : 80 ≤ total A w U B + (∑ x ∈ B, w x) * ∑ x ∈ C, w x := by
    rw [mul_comm]
    omega
  obtain ⟨smallC,ic⟩ := small_side h cap deg bu cu bc (by rw [add_comm]; exact eq) nearB
  have cb (y) (i : y ∈ C) : neighborsIn A U y ⊆ B := by
    intro z j
    by_contra n
    exact ic i (mem_sdiff.mpr ⟨(mem_neighbors.mp j).1,n⟩) (mem_neighbors.mp j).2
  have highB : total A w U B ≤ (∑ x ∈ B, w x) * ∑ x ∈ C, w x :=
    max_cost (A := A) (w := w) (U := U) (X := B) (Y := C)
      (fun x i => sum_le_sum_of_subset (bc x i))
  rw [mul_comm] at highB
  have nearC : 80 ≤ total A w U C + (∑ x ∈ C, w x) * ∑ x ∈ B, w x := by omega
  have smallB := (small_side h cap deg cu bu cb eq nearC).1
  have both : C.card + B.card = U.card := card_sdiff_add_card_eq_card bu
  change U.card ≤ 8
  omega

end Erdos151.MarkSums
