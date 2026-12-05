import Mathlib

/-!
# Unequal Max Cut: candidate formalization of the first core lemmas

This source has not been compiled against the pinned Lean toolchain. It is
not an end-to-end verification. It covers only sum regrouping and exact
integer comparisons used in the written argument.
-/

open scoped BigOperators

namespace UnequalCutCoreCandidate

theorem regroupByOwner {Term Pair : Type*} [Fintype Term] [Fintype Pair]
    (owner : Term → Pair) (value : Term → ℤ) :
    (∑ t : Term, value t) =
      ∑ p : Pair, ∑ t ∈ Finset.univ.filter (fun t => owner t = p), value t := by
  classical
  symm
  calc
    (∑ p : Pair, ∑ t ∈ Finset.univ.filter (fun t => owner t = p), value t) =
      ∑ p : Pair, ∑ t : Term, if owner t = p then value t else 0 := by
        simp only [Finset.sum_filter]
    _ = ∑ t : Term, ∑ p : Pair, if owner t = p then value t else 0 := by
        rw [Finset.sum_comm]
    _ = ∑ t : Term, value t := by
        simp [eq_comm]

theorem firstAlphabetConstant :
    (1000000 : ℕ)^16 < 35588^16 * 2^77 := by norm_num

theorem secondAlphabetConstant :
    (1000000 : ℕ)^16 < 52557^16 * 2^68 := by norm_num

theorem bracketCertificate :
    ((1035588 : ℕ) * 1052557)^8 < 2 * ((1000000 : ℕ)^2)^8 := by norm_num

theorem narrowerDirectOverhead :
    (9 : ℕ)^40 < 2^127 := by norm_num

theorem equalRoleExponentSlack :
    (1049 : ℕ) * 10000 < 59603 * 176 := by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cutBaseCertificate :
    (1000 : ℕ)^802 * 2^795 < 1988^802 := by norm_num

#print axioms regroupByOwner
#print axioms firstAlphabetConstant
#print axioms secondAlphabetConstant
#print axioms bracketCertificate
#print axioms narrowerDirectOverhead
#print axioms equalRoleExponentSlack
#print axioms cutBaseCertificate

end UnequalCutCoreCandidate
