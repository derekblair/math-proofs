import VertexCoverMoments
import GapWords
import Mathlib

set_option linter.unusedSectionVars false

namespace GapWordCoefficients
open Finsupp
variable {T : Type*} [Fintype T] [DecidableEq T]
variable (allowed : T → Prop) [DecidablePred allowed]

def row (_ : Unit) (j : T) : ℚ := if allowed j then 1 else 0
def z : Unit → ℕ := fun _ => 0

noncomputable def gapCoeff (N : T →₀ ℕ) : ℚ :=
  VertexCoverMoments.G (row allowed) (VertexCoverMoments.bump z ()) N

theorem admissible_iff (N : T →₀ ℕ) (j : T) :
    single j 1 ≤ N ↔ 0 < N j := by
  constructor
  · intro h
    have h' := h j
    simpa [Nat.succ_le_iff] using h'
  · intro h j'
    by_cases he : j' = j
    · subst j'; simpa [Nat.succ_le_iff] using h
    · simp [single_eq_of_ne he]

theorem decrement_eq (N : T →₀ ℕ) (j : T) :
    ((N - single j 1 : T →₀ ℕ) : T → ℕ) = GapWords.decrement N j := by
  funext j'
  by_cases h : j' = j <;> simp [GapWords.decrement, Finsupp.tsub_apply, h]

theorem sum_decrement (N : T →₀ ℕ) (j : T) (h : 0 < N j) :
    (∑ i, (N - single j 1 : T →₀ ℕ) i) < ∑ i, N i := by
  have hA : single j 1 ≤ N := (admissible_iff N j).2 h
  have hEq : (N - single j 1) + single j 1 = N := tsub_add_cancel_of_le hA
  have hs := congrArg (fun a : T →₀ ℕ => ∑ i, a i) hEq
  simp only [Finsupp.add_apply, Finset.sum_add_distrib] at hs
  have hi : (∑ i : T, single j 1 i) = 1 := by simp [single_apply]
  omega

theorem gap_recurrence (N : T →₀ ℕ) :
    gapCoeff allowed N = (if N = 0 then 1 else 0) +
      ∑ j ∈ Finset.univ.filter (fun j => allowed j ∧ 0 < N j),
        gapCoeff allowed (N-single j 1) := by
  have ce := VertexCoverMoments.ceCoeff (row allowed) z () N
  unfold gapCoeff
  rw [ce, Finset.sum_filter]
  have hb : VertexCoverMoments.G (row allowed) z N = if N = 0 then 1 else 0 := by
    simp [VertexCoverMoments.G, VertexCoverMoments.moments, z, MvPowerSeries.coeff_one]
  rw [hb]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases ha : allowed j <;> by_cases hp : 0 < N j
  · have hs := (admissible_iff N j).2 hp
    simp [row, VertexCoverMoments.prev, ha, hp, hs]
  · have hz : N j = 0 := Nat.eq_zero_of_not_pos hp
    simp [row, VertexCoverMoments.prev, ha, hz]
  · simp [row, ha, hp]
  · simp [row, ha, hp]

/-- The reciprocal of one allowed-type linear form counts actual ordered
words, not just an abstract array satisfying the recurrence. -/
theorem gapCoeff_countsWords (N : T →₀ ℕ) :
    gapCoeff allowed N = (GapWords.W allowed N : ℚ) := by
  rw [gap_recurrence]
  have hh := congrArg (fun z : ℕ => (z : ℚ)) (GapWords.W_recurrence allowed (⇑N))
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hh
  rw [hh]
  have hzero : (⇑N = fun _ => 0) ↔ N = 0 := by
    constructor
    · intro h; ext i; exact congrFun h i
    · intro h; subst N; rfl
  simp only [hzero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjp : 0 < N j := (Finset.mem_filter.mp hj).2.2
  rw [gapCoeff_countsWords (N-single j 1), decrement_eq]
termination_by ∑ i, N i
decreasing_by exact sum_decrement _ _ hjp

#print axioms gap_recurrence
#print axioms gapCoeff_countsWords
end GapWordCoefficients
