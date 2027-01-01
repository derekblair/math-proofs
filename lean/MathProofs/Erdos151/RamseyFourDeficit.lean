import MathProofs.Erdos151.RamseyLowPairs

/-! Four marks force degree five. The open neighborhoods of such
vertices are disjoint and can spend only the degree deficits at
vertices carrying at most two marks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

def quads (L : Point → Label) := univ.filter fun x => (L x).card = 4

theorem quad_count (h : Rows A L) :
    (∑ x, (L x).card) + 3 * (blank L).card + 2 * (once L).card ≤
      102 + (quads L).card := by
  have each (x : Point) (_ : x ∈ univ) :
      (L x).card + 3 * zeroWt (L x).card + 2 * (if x ∈ once L then 1 else 0) ≤
        3 + if (L x).card = 4 then 1 else 0 := by
    have := h.degree x
    have := min_five h.thin x
    simp only [zeroWt,mem_once]
    split_ifs <;> omega
  have t := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at t
  exact t

theorem quad_degree (h : Rows A L) (i : x ∈ quads L) :
    (neighborsIn A univ x).card = 5 := by
  have := (mem_filter.mp i).2
  have := min_five h.thin x
  have := h.degree x
  omega

theorem quad_neighbor (h : Rows A L) (i : x ∈ quads L) (j : y ∈ neighborsIn A univ x) :
    (L y).card ≤ 2 := by
  have size : (L x ∪ L y).card ≤ 6 := by simpa using card_le_univ (L x ∪ L y)
  rw [card_union_of_disjoint (h.apart _ _ (mem_neighbors.mp j).2),(mem_filter.mp i).2] at size
  omega

theorem quad_rowsum (h : Rows A L) (i : x ∈ quads L) :
    186 + 2 * rowsum A univ x ≤ mass A univ := by
  have size : (dual A univ x).card = 28 := by
    have t := dual_size (G := A) (mem_univ x)
    rw [card_univ,Fintype.card_fin,quad_degree h i] at t
    omega
  have := (active_inputs (V := Point)).at28 (h.thin.away (mem_univ x)) size
  have := h.thin.mass_split (mem_univ x)
  omega

/-- A common neighbor would leave at least 23 vertices after two deletions. -/
theorem quad_packing (h : Rows A L) (f : Point → ℕ) {a : ℕ}
    (cost : ∀ x ∈ quads L, a ≤ ∑ y ∈ neighborsIn A univ x, f y) :
    (quads L).card * a ≤ ∑ y, f y := by
  have dis : (↑(quads L) : Set Point).PairwiseDisjoint (neighborsIn A univ) := by
    intro x i y j ne
    have t := LowPairs.common h.thin ne (quad_degree h i).le (quad_degree h j).le (by decide)
    apply disjoint_left.mpr
    intro z p q
    have := card_pos.mpr (show (label A univ x y).Nonempty from
      ⟨z,mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp p).2,(mem_neighbors.mp q).2⟩⟩)
    omega
  have bound := sum_le_sum_of_subset (f := f)
    (subset_univ ((quads L).biUnion (neighborsIn A univ)))
  rw [sum_biUnion dis] at bound
  have t := sum_le_sum cost
  rw [sum_const,smul_eq_mul] at t
  exact t.trans bound

/-- Count only deficits below b at labels of size at most two. -/
def smallDeficit (b i d : ℕ) := if i ≤ 2 then b - d else 0

theorem quad_deficit (h : Rows A L) (b : ℕ) :
    (quads L).card * (186 + 10*b - mass A univ) ≤
      2 * ∑ x, smallDeficit b (L x).card (neighborsIn A univ x).card := by
  rw [mul_sum]
  apply quad_packing h
  intro x i
  have each (y) (j : y ∈ neighborsIn A univ x) :
      b ≤ smallDeficit b (L y).card (neighborsIn A univ y).card + (neighborsIn A univ y).card := by
    rw [smallDeficit,if_pos (quad_neighbor h i j)]
    omega
  have t := sum_le_sum each
  rw [sum_const,smul_eq_mul,quad_degree h i,sum_add_distrib] at t
  have r := quad_rowsum h i
  unfold rowsum at r
  rw [← mul_sum]
  omega

/-- The first argument counts both orientations of each residual edge. -/
def QuadPass (m t p s : ℕ) : Prop :=
  (s + 3*t + 2*p - 102) * (264 - m) + 2*m + 4*s + 8*t + 4*p ≤ 816

/-- Keep the actual number of four-mark labels before bounding it below. -/
theorem quad_charge (h : Rows A L) (upper : mass A univ ≤ 264) :
    (quads L).card * (264 - mass A univ) + 2*mass A univ +
      4*(∑ x, (L x).card) + 8*(blank L).card + 4*(once L).card ≤ 816 := by
  have packed := quad_deficit h 8
  rw [show 186 + 10 * 8 - mass A univ = 264 - mass A univ + 2 by omega,mul_add] at packed
  have each (x : Point) (_ : x ∈ univ) :
      smallDeficit 8 (L x).card (neighborsIn A univ x).card + (neighborsIn A univ x).card +
        2 * (L x).card + 4 * zeroWt (L x).card +
        2 * (if x ∈ once L then 1 else 0) ≤ 12 + if (L x).card = 4 then 1 else 0 := by
    have := h.thin.deg (mem_univ x)
    have := h.degree x
    have := min_five h.thin x
    simp only [smallDeficit,zeroWt,mem_once]
    split_ifs <;> omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  unfold quads mass at *
  omega

theorem quad_pass (h : Rows A L) (upper : mass A univ ≤ 264) :
    QuadPass (mass A univ) (blank L).card (once L).card (∑ x, (L x).card) := by
  have packed := quad_charge h upper
  have count := quad_count h
  have le := Nat.mul_le_mul_right (264 - mass A univ) (show
    (∑ x, (L x).card) + 3 * (blank L).card + 2 * (once L).card - 102 ≤
      (quads L).card by omega)
  unfold QuadPass
  omega

end Erdos151.MarkSums
