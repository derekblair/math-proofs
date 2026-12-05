import Mathlib
import Mathlib.LinearAlgebra.Lagrange

namespace ExactPerturbation
open Polynomial

def grid (K : ℕ) : Finset ℚ :=
  (Finset.range K).image (fun j : ℕ => (j : ℚ)+1)

theorem grid_card (K : ℕ) : (grid K).card = K := by
  unfold grid
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro a b hab
  exact_mod_cast (show (a : ℚ) = (b : ℚ) by linarith)

theorem grid_pos {K : ℕ} {t : ℚ} (ht : t ∈ grid K) : 0 < t := by
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp ht
  rw [← ha]
  positivity

theorem enough_good (bad : ℚ[X]) (hnz : bad ≠ 0) (N : ℕ) :
    N+1 ≤ ((grid (N+1+bad.natDegree)).filter (fun t => eval t bad ≠ 0)).card := by
  classical
  let s := grid (N+1+bad.natDegree)
  have subset : s.filter (fun t => eval t bad = 0) ⊆ bad.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hnz]
    exact (Finset.mem_filter.mp hx).2
  have hc : (s.filter (fun t => eval t bad = 0)).card ≤ bad.natDegree :=
    le_trans (Finset.card_le_card subset)
      (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' bad))
  have hsum := Finset.card_filter_add_card_filter_not (s := s) (fun t => eval t bad = 0)
  change (s.filter (fun t => eval t bad = 0)).card +
    (s.filter (fun t => eval t bad ≠ 0)).card = s.card at hsum
  have hs : s.card = N+1+bad.natDegree := grid_card _
  change N+1 ≤ (s.filter (fun t => eval t bad ≠ 0)).card
  omega

theorem lagrange_recovers (p : ℚ[X]) (s : Finset ℚ) (N : ℕ)
    (hd : p.natDegree ≤ N) (hs : N < s.card) :
    Lagrange.interpolate s id (fun t => eval t p) = p := by
  symm
  apply Lagrange.eq_interpolate (v := id) (s := s)
  · exact fun _ _ _ _ e => e
  · calc
      p.degree ≤ (N : WithBot ℕ) := degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hd)
      _ < (s.card : WithBot ℕ) := WithBot.coe_lt_coe.mpr hs

def recursiveWork (D : ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => D * recursiveWork D n r + D * (n+1)

def parameterWork (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => D * parameterWork D r + D

/-- Parameter-only initialization branching does not exponentiate the population. -/
theorem work_linear (D n r : ℕ) :
    recursiveWork D n r ≤ (n+1)*parameterWork D r := by
  induction r with
  | zero => simp [recursiveWork, parameterWork]
  | succ r ih =>
    simp only [recursiveWork, parameterWork, Nat.mul_add, mul_comm (n+1) D,
      Nat.add_le_add_iff_right]
    simpa [Nat.mul_left_comm] using Nat.mul_le_mul_left D ih

#print axioms enough_good
#print axioms lagrange_recovers
#print axioms work_linear
end ExactPerturbation
