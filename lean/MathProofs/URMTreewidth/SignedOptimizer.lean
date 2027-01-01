import MathProofs.URMTreewidth.DP
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Signed URM optimization with a selectable edge set

Only the objective is masked. In particular an edge outside the mask can still
destroy uniqueness in an induced subgraph. Downward closure lets us discard
all edges of nonpositive weight after the natural-weight optimization.
-/

namespace URMTreewidth

open Finset

variable {V : Type*} [LinearOrder V]

def signedWeight (w : Sym2 V → ℤ) (M : Finset (Sym2 V)) : ℤ :=
  ∑ e ∈ M, w e

def maskedWeight (w : Sym2 V → ℤ) (A : Finset (Sym2 V)) (e : Sym2 V) : ℕ :=
  if e ∈ A then (w e).toNat else 0

def signedOptimizer (w : Sym2 V → ℤ) (td : NiceTD V) (A : Finset (Sym2 V)) : ℤ :=
  urmOptimizer (maskedWeight w A) td

variable [Fintype V] {G : SimpleGraph V} {t : ℕ} {td : NiceTD V}

theorem signedWeight_le_optimizer (h : NiceTD.RootValid G t td)
    (w : Sym2 V → ℤ) {A M : Finset (Sym2 V)} (hu : IsUniquelyRestricted G M)
    (ha : M ⊆ A) : signedWeight w M ≤ signedOptimizer w td A := by
  unfold signedOptimizer
  rw [urmOptimizer_eq_maxWeightURM _ h]
  refine le_trans ?_ (Int.ofNat_le.mpr (matchWeight_le_maxWeightURM
    (w := maskedWeight w A) hu))
  unfold signedWeight matchWeight
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro e he
  simp only [maskedWeight, ha he, ite_true]
  omega

theorem signedOptimizer_attained (h : NiceTD.RootValid G t td)
    (w : Sym2 V → ℤ) (A : Finset (Sym2 V)) :
    ∃ M ⊆ A, IsUniquelyRestricted G M ∧ signedWeight w M = signedOptimizer w td A := by
  obtain ⟨N, hu, heq⟩ := exists_urm_eq_maxWeightURM G (maskedWeight w A)
  refine ⟨N.filter (fun e => e ∈ A ∧ 0 < w e),
    fun _ he => (mem_filter.mp he).2.1, hu.subset (filter_subset _ _), ?_⟩
  unfold signedOptimizer signedWeight
  rw [urmOptimizer_eq_maxWeightURM _ h, ← heq, sum_filter]
  unfold matchWeight
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  unfold maskedWeight
  by_cases ha : e ∈ A
  · simp only [ha, true_and, ite_true]
    split <;> omega
  · simp [ha]

end URMTreewidth
