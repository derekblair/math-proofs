import MathProofs.Erdos151.RamseyRoot
import Mathlib.Tactic.IntervalCases

/-! Count private vertices and the incidences of nonneighbors with
the root neighborhood. The resulting bound on every degree uses
no previously assumed Ramsey number. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {k : ℕ} {v x w : V}

def singles (G : SimpleGraph V) (S : Finset V) (v : V) :=
  (dual G S v).filter fun x => (label G S v x).card = 1

def rowsum (G : SimpleGraph V) (S : Finset V) (v : V) :=
  ∑ w ∈ neighborsIn G S v, (neighborsIn G S w).card

def mass (G : SimpleGraph V) (S : Finset V) := ∑ w ∈ S, (neighborsIn G S w).card

theorem Thin.cross (h : Thin G S k) (m : v ∈ S) :
    ∑ x ∈ dual G S v, (label G S v x).card + (neighborsIn G S v).card =
      rowsum G S v := by
  unfold label rowsum
  rw [incidence_flip]
  have e := sum_congr (s₁ := neighborsIn G S v) rfl (fun _ u => h.row_size m u)
  rwa [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at e

/-- Vertices at distance greater than two from v, including other components. -/
def distant (G : SimpleGraph V) (S : Finset V) (v : V) :=
  (dual G S v).filter fun i => (label G S v i).card = 0

theorem Thin.distant_count (h : Thin G S k) (m : v ∈ S) :
    S.card ≤ rowsum G S v + 1 + (distant G S v).card := by
  have each (i) (_ : i ∈ dual G S v) : 1 ≤ (label G S v i).card +
      if (label G S v i).card = 0 then 1 else 0 := by split <;> omega
  have p := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib,← sum_filter,sum_const,
    smul_eq_mul,mul_one] at p
  have := h.cross m
  have := dual_size (G := G) m
  unfold distant
  omega

theorem Thin.distant_cap {d j : ℕ} (h : Thin G S k) (m : v ∈ S)
    (count : (neighborsIn G S v).card = d) (sum : k = j + d) :
    Thin G (distant G S v) j := by
  have sub : distant G S v ⊆ dual G S v := filter_subset _ _
  refine ⟨(h.restrict (sub.trans sdiff_subset)).tf,?_⟩
  intro I s ind
  have t := h.substitute (T := ∅) m (s.trans sub) ind (by
    intro i t
    rw [card_eq_zero.mp (mem_filter.mp (s t)).2])
  rw [card_empty] at t
  omega

theorem Thin.private_capacity (h : Thin G S k) (m : v ∈ S)
    (u : w ∈ neighborsIn G S v) :
    (neighborsIn G (singles G S v) w).card + (neighborsIn G S v).card ≤ k + 1 := by
  let I := neighborsIn G (singles G S v) w
  have sub : I ⊆ dual G S v := (filter_subset _ _).trans (filter_subset _ _)
  have inc : I ⊆ neighborsIn G S w :=
    filter_subset_filter _ ((filter_subset _ _).trans sdiff_subset)
  have ind := (neighbors_independent h.tf (mem_neighbors.mp u).1).subset inc
  rw [← card_singleton w]
  apply h.substitute m sub ind
  intro i im
  have n := (mem_filter.mp (mem_neighbors.mp im).1).2
  have a : w ∈ label G S v i := mem_neighbors.mpr ⟨u,(mem_neighbors.mp im).2.symm⟩
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr a)
    (by rw [n,card_singleton])).symm.subset

theorem Thin.private_total (h : Thin G S k) (m : v ∈ S) :
    (singles G S v).card + (neighborsIn G S v).card * (neighborsIn G S v).card ≤
      (neighborsIn G S v).card * (k + 1) := by
  have n := sum_le_sum (s := neighborsIn G S v) (fun _ u => h.private_capacity m u)
  rw [sum_add_distrib,incidence_flip,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at n
  have one (i) (hi : i ∈ singles G S v) :
      (neighborsIn G (neighborsIn G S v) i).card = 1 := (mem_filter.mp hi).2
  rwa [sum_congr rfl one,sum_const,smul_eq_mul,mul_one] at n

theorem Saturated.single_lower (h : Saturated G S k) (m : v ∈ S) :
    2 * (dual G S v).card + (neighborsIn G S v).card ≤
      rowsum G S v + (singles G S v).card := by
  have each (i) (hi : i ∈ dual G S v) : 2 ≤ (label G S v i).card +
      if (label G S v i).card = 1 then 1 else 0 := by
    have := card_pos.mpr (h.label_nonempty m hi)
    split <;> omega
  have n := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at n
  rw [← h.toThin.cross m]
  unfold singles
  omega

theorem Thin.rowsum_le (h : Thin G S k) (v : V) :
    rowsum G S v ≤ (neighborsIn G S v).card * k := by
  have n := sum_le_sum (s := neighborsIn G S v)
    (fun _ u => h.deg (mem_neighbors.mp u).1)
  rwa [sum_const,smul_eq_mul] at n

/-- In the usual notation d = deg(v), D = k, n = |S|, this gives
2(n - 1) ≤ d(2D + 2 - d). Keeping the row sum also bounds the total
degree deficit of all neighbors of v. -/
theorem Saturated.local_count (h : Saturated G S k) (m : v ∈ S) :
    2 * S.card + (neighborsIn G S v).card * (neighborsIn G S v).card ≤
      rowsum G S v + (neighborsIn G S v).card * (k + 2) + 2 := by
  have n := h.single_lower m
  have p := h.toThin.private_total m
  have := dual_size (G := G) m
  rw [Nat.mul_add] at p
  rw [Nat.mul_add]
  omega

theorem Saturated.degree_test (h : Saturated G S k) (m : v ∈ S) :
    2 * S.card + (neighborsIn G S v).card * (neighborsIn G S v).card ≤
      (neighborsIn G S v).card * (2 * k + 2) + 2 := by
  have n := h.local_count m
  have := h.toThin.rowsum_le v
  rw [Nat.mul_add] at n
  rw [Nat.mul_add,Nat.mul_left_comm _ 2 k]
  omega

theorem Saturated.min28 (h : Saturated G S 7) (n : S.card = 28) (m : v ∈ S) :
    5 ≤ (neighborsIn G S v).card := by
  have q := h.degree_test m
  rw [n] at q
  by_contra! low
  generalize (neighborsIn G S v).card = d at *
  interval_cases d <;> omega

theorem Saturated.min41 (h : Saturated G S 9) (n : S.card = 41) (m : v ∈ S) :
    6 ≤ (neighborsIn G S v).card := by
  have q := h.degree_test m
  rw [n] at q
  by_contra! low
  generalize (neighborsIn G S v).card = d at *
  interval_cases d <;> omega

theorem Saturated.min18 (h : Saturated G S 5) (n : S.card = 18) (m : v ∈ S) :
    (neighborsIn G S v).card = 5 := by
  have q := h.degree_test m
  have := h.toThin.deg m
  rw [n] at q
  generalize (neighborsIn G S v).card = d at *
  interval_cases d <;> omega

theorem Saturated.min23 (h : Saturated G S 6) (n : S.card = 23) (m : v ∈ S) :
    5 ≤ (neighborsIn G S v).card := by
  have q := h.degree_test m
  rw [n] at q
  by_contra! low
  generalize (neighborsIn G S v).card = d at *
  interval_cases d <;> omega

theorem Saturated.min24 (h : Saturated G S 6) (n : S.card = 24) (m : v ∈ S) :
    (neighborsIn G S v).card = 6 := by
  have q := h.degree_test m
  have := h.toThin.deg m
  rw [n] at q
  generalize (neighborsIn G S v).card = d at *
  interval_cases d <;> omega

end Erdos151
