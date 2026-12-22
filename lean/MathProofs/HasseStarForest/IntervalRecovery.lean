import MathProofs.HasseStarForest.IntervalResidue
import MathProofs.HasseStarForest.StanleyIdentity

namespace HasseStarForest.IntervalGrouping
open IntervalStarOracleSize IntervalStarHasse OracleResidue OraclePolytope
open MeasureTheory OrderPolytope ItemPolynomial OrderedIntegral IntervalPrimeFilter
open scoped Classical ENNReal
noncomputable section
variable {K : ℕ} {E : Type} [DecidableEq E] [Fintype E] (src : E → Fin K)
  (dst : E → Option (Fin K)) (d : E → ℕ) (P : Fin K → Type)
  [∀ i, Fintype (P i)] [Fintype (Node K E (starLeaves d) P)]

local notation "L" => Node K E (starLeaves d) P
local notation "R" => oracleLe src dst (starLeaves d) P
local notation "D" => (fun i => Fintype.card (P i))

/-- Stanley and Fubini for arbitrary padding, without a prime-dependent choice. -/
theorem count_moment (hd : ∀ e, 0 < d e) (hfwd : Cut.Forward src dst) :
    (Nat.card (LinearExtensions L R) : ℚ) =
      ((Fintype.card L).factorial : ℚ) * ((∏ e, (d e : ℚ))⁻¹ *
        orderedMoment (oraclePoly ℚ src dst d D)) := by
  have hlt : ∀ e j, dst e = some j → src e < j := by
    intro e j hj
    have h := hfwd e
    rw [Cut.dstNode_eq_castSucc.2 hj] at h
    exact Fin.lt_def.mp h
  have po := oracleLe_partialOrder src dst (starLeaves d) P hlt
  have stan : (volume (orderPolytope R)).toReal =
      (Nat.card (LinearExtensions L R) : ℝ) / ((Fintype.card L).factorial : ℝ) :=
    @StanleyIdentity.volume_orderPolytope_eq L _ _
      (PartialOrder.mk (toPreorder := Preorder.mk (toLE := ⟨R⟩)
        (toLT := ⟨fun a b => R a b ∧ ¬ R b a⟩)
        (le_refl := po.refl) (le_trans := po.trans)) (le_antisymm := po.antisymm))
  have hn : 0 ≤ ∫ q, Set.indicator (orderPolytope R) (fun _ => (1 : ℝ)) q ∂volume :=
    integral_nonneg fun q => Set.indicator_nonneg (fun _ _ => zero_le_one) q
  have hi := integral_indicator_oraclePolytope src dst d P hd hfwd
  have hm := oraclePoly_map (algebraMap ℚ ℝ) src dst d D
  rw [← hm, iterIntegral_eval_cast] at hi
  rw [volume_orderPolytope R, ENNReal.toReal_ofReal hn] at stan
  have key := (div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero (Fintype.card L) :
    ((Fintype.card L).factorial : ℝ) ≠ 0)).mp (stan.symm.trans hi)
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_inv, Rat.cast_prod]
  simp only [Rat.cast_natCast]
  exact key.trans (mul_comm _ _)

theorem count_residue (hd : ∀ e, 0 < d e) (hfwd : Cut.Forward src dst)
    {p : ℕ} [Fact p.Prime] (hp : K + ((∑ t, Fintype.card (P t)) + ∑ e, d e) < p) :
    (Nat.card (LinearExtensions L R) : ZMod p) =
      ((Fintype.card L).factorial : ZMod p) * ((∏ e, (d e : ZMod p))⁻¹ *
        residue src dst d D p) := by
  have nz : (∏ e, (d e : ZMod p)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro e _
    have he : d e ≤ ∑ i, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
    intro eq
    have hz := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (by omega : d e < p), ZMod.val_zero] at hz
    exact (hd e).ne' hz
  apply reducesUnique (q := (Nat.card (LinearExtensions L R) : ℚ))
  · simpa using (reducesInt (p := p) (Nat.card (LinearExtensions L R)))
  rw [count_moment src dst d P hd hfwd]
  apply reducesMul
  · simpa using (reducesInt (p := p) (Fintype.card L).factorial)
  refine reducesMul ?_ (moment_residue src dst d D hp)
  exact ⟨1, ∏ e, (d e : ℤ), by simpa using nz, by simp, by simp⟩

end
end HasseStarForest.IntervalGrouping
