import MathProofs.Erdos151.RamseyFloor39

/-! At 126 edges the deletion floors constrain both sides of an
arbitrary set U. When its vertices have already used sixteen units
of deletion surplus, no degree five is possible anywhere. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

/-- Below degree seven each missing degree costs at least two.
A degree five costs another three, even if it is outside U. -/
theorem no_five_of_cost (h : Rows A L) (m : mass A univ = 252) (U : Finset Point)
    (spent : links A U univ + 8 ≤ 7 * U.card) :
    7 * U.card ≤ links A U univ + 9 ∧ ∀ x, 6 ≤ (neighborsIn A univ x).card := by
  have local_cost (d : ℕ) (lo : 5 ≤ d) (hi : d ≤ 8) :
      14 + (if d = 5 then 3 else 0) ≤ cutCost d + 2*d := by
    interval_cases d <;> decide
  let penalty := fun x => if (neighborsIn A univ x).card = 5 then 3 else 0
  have each (x : Point) (_ : x ∈ univ) :
      (if x ∈ U then 14 else 0) + penalty x ≤
        cutCost (neighborsIn A univ x).card + (if x ∈ U then 2*(neighborsIn A univ x).card else 0) := by
    unfold penalty
    have := local_cost _ (min_five h.thin x) (h.thin.deg (mem_univ x))
    by_cases i : x ∈ U
    · simpa only [if_pos i] using this
    simp only [if_neg i]
    by_cases eq : (neighborsIn A univ x).card = 5
    · rw [if_pos eq] at this ⊢
      omega
    rw [if_neg eq]
    omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,← mul_sum] at total
  have cap := cut_budget h
  rw [m] at cap
  unfold links at spent ⊢
  refine ⟨by omega,?_⟩
  intro x
  have one := single_le_sum (f := penalty)
    (fun _ _ => Nat.zero_le _) (mem_univ x)
  have := min_five h.thin x
  by_contra! small
  have eq : penalty x = 3 := if_pos (show (neighborsIn A univ x).card = 5 by omega)
  omega

private theorem neighbor_floor (h : Thin A univ 8) (m : mass A univ = 252) (x : Point)
    (lo : 6 ≤ (neighborsIn A univ x).card) :
    rowsum A univ x + 11 ≤ 9 * (neighborsIn A univ x).card := by
  have floor (d : ℕ) (low : 6 ≤ d) (high : d ≤ 8) :
      137 ≤ DeepFloors.raised (33-d) + 9*d := by
    interval_cases d <;> decide
  have size : 33 - (neighborsIn A univ x).card = (dual A univ x).card := by
    have t := dual_size (G := A) (mem_univ x)
    rw [card_univ,Fintype.card_fin] at t
    omega
  have line := floor _ lo (h.deg (mem_univ x))
  rw [size] at line
  have := DeepFloors.raised_floor h (by simp) (mem_univ x)
  have := h.mass_split (mem_univ x)
  omega

/-- Sum the neighbor-degree bound over D, the complement of U.
Each edge from D to U reaches degree at least six. Among the
internal incidences each unit missing from eight costs at most seven. -/
theorem outside_doubles (h : Thin A univ 8) (m : mass A univ = 252)
    (lo : ∀ x, 6 ≤ (neighborsIn A univ x).card) (U : Finset Point) :
    2 * mass A U + 45 * U.card ≤ 18 + 8 * links A U univ := by
  let D := univ \ U
  have whole : D ∪ U = univ := sdiff_union_of_subset (subset_univ U)
  have sep : Disjoint D U := sdiff_disjoint
  have size : D.card + U.card = 34 := by
    rw [← card_union_of_disjoint sep,whole,card_univ,Fintype.card_fin]
  let v := fun y => (neighborsIn A D y).card * (neighborsIn A univ y).card
  have upper := sum_le_sum (s := D) fun x _ => neighbor_floor h m x (lo x)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at upper
  unfold rowsum at upper
  rw [TripleWalks.by_middle] at upper
  have part : ∑ y, v y = (∑ y ∈ D, v y) + ∑ y ∈ U, v y := by
    rw [← sum_union sep,whole]
  have count : (∑ y ∈ D, v y) + (∑ y ∈ U, v y) + D.card * 11 ≤ 9 * links A D univ := by
    rw [← part]
    exact upper
  have internal (x : Point) (_ : x ∈ D) :
      8 * (neighborsIn A D x).card + 7 * (neighborsIn A univ x).card ≤ v x + 56 := by
    have le : (neighborsIn A D x).card ≤ (neighborsIn A univ x).card :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    have low := lo x
    have high := h.deg (mem_univ x)
    unfold v
    rcases (show (neighborsIn A univ x).card = 6 ∨ (neighborsIn A univ x).card = 7 ∨
        (neighborsIn A univ x).card = 8 by omega) with e|e|e <;> rw [e] <;> omega
  have outer (x : Point) (_ : x ∈ U) : 6 * (neighborsIn A D x).card ≤ v x := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (lo x)
  have a := sum_le_sum internal
  have b := sum_le_sum outer
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at a
  rw [← mul_sum] at b
  have c := links_add (G := A) (U := univ) sep
  have d := links_split (G := A) (U := D) sep
  have e := links_split (G := A) (U := U) sep
  rw [whole,links_self,m] at c
  rw [whole,links_flip A D U] at d
  rw [whole,links_self A U] at e
  unfold links at c d e count ⊢
  omega

end Erdos151.MarkSums
