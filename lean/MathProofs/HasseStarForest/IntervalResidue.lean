import MathProofs.HasseStarForest.CoefficientTable
import MathProofs.HasseStarForest.IntervalPrimeFilter

namespace HasseStarForest.IntervalGrouping
open Finset OrderedIntegral ItemPolynomial IntervalPrimeFilter
noncomputable section
open scoped Classical
variable {K : ℕ} {E : Type} [Fintype E] (src : E → Fin K) (dst : E → Option (Fin K))
  (d : E → ℕ) (D : Fin K → ℕ)

def exponent (h : Slot K → ℕ) (t : Fin K) :=
  D t + ∑ i, contribution i (h i) (mass src dst d i - h i) t

theorem total_mass : ∑ i, mass src dst d i = ∑ e, d e :=
  sum_fiberwise univ (fun e => (src e, dst e)) d

theorem exponent_bound (h : Slot K → ℕ) (hh : ∀ i, h i ≤ mass src dst d i) :
    ∑ t, exponent src dst d D h t ≤ (∑ t, D t) + ∑ e, d e := by
  unfold exponent
  rw [sum_add_distrib, sum_comm (s := univ) (t := univ), ← total_mass src dst d]
  apply Nat.add_le_add_left
  refine sum_le_sum fun i _ => ?_
  have hi := hh i
  unfold contribution
  rw [sum_add_distrib]
  cases he : i.2 with
  | none => simpa using hi
  | some j => simp [Nat.add_sub_of_le hi]

theorem denominator_bound (h : Slot K → ℕ) (hh : ∀ i, h i ≤ mass src dst d i)
    (t : Fin K) :
    t.val + 1 + prefixSum (exponent src dst d D h) t ≤ K + ((∑ t, D t) + ∑ e, d e) :=
  Nat.add_le_add t.isLt ((sum_le_sum_of_subset (subset_univ _)).trans
    (exponent_bound src dst d D h hh))

def row (i : Slot K) (j : ℕ) : ℤ :=
  ((table (mass src dst d i + 1) ((items src dst i).toList.map d))[j]?).getD 0

def residue (p : ℕ) [Fact p.Prime] : ZMod p :=
  ∑ h ∈ Fintype.piFinset (fun i => range (mass src dst d i + 1)),
    (∏ i, (row src dst d i (h i) : ZMod p)) * monoDen (exponent src dst d D h)

theorem moment_residue {p : ℕ} [Fact p.Prime]
    (hp : K + ((∑ t, D t) + ∑ e, d e) < p) :
    Reduces p (orderedMoment (oraclePoly ℚ src dst d D)) (residue src dst d D p) := by
  rw [tableMoment, residue]
  apply reducesSum
  intro h hh
  apply reducesMul
  · exact reducesProd _ _ _ fun i _ => reducesInt (row src dst d i (h i))
  · apply reducesProd
    intro t _
    let b := t.val + 1 + prefixSum (exponent src dst d D h) t
    have hb : b < p := lt_of_le_of_lt (denominator_bound src dst d D h
      (fun i => Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hh i))) t) hp
    have nz : (b : ZMod p) ≠ 0 := by
      intro he
      have eq := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt hb, ZMod.val_zero] at eq
      unfold b at eq
      omega
    refine ⟨1, b, by simpa using nz, ?_, ?_⟩
    · simp [b, exponent]
    · simp [b]

end
end HasseStarForest.IntervalGrouping
