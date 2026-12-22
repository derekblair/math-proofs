import MathProofs.HasseStarForest.IntervalSchedule
import MathProofs.HasseStarForest.FactorGraph

namespace HasseStarForest.IntervalGrouping
open ChainFactors IntervalFactorClique PartiteClique Finset OrderedIntegral
open scoped Classical
noncomputable section
variable {K n p : ℕ} [Fact p.Prime] {E : Type} [Fintype E]
  (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (D : Fin K → ℕ)

def blockEnd (t : Fin K) : Fin (K * width K + 1) :=
  ⟨width K * (t.val + 1), Nat.lt_succ_of_le
    ((Nat.mul_le_mul_left _ t.isLt).trans_eq (Nat.mul_comm _ _))⟩

def unary : Var (Slot K) (K * width K) → Fin (n+1) → ZMod p
  | .inl i, a => if a.val ≤ mass src dst d i then (row src dst d i a.val : ZMod p) else 0
  | .inr j, a => ∏ t : Fin K, if j = blockEnd t then (a.val : ZMod p)⁻¹ else 1

def queryGraph (n p : ℕ) [Fact p.Prime] : PartiteGraph (5*K^2 + 3*K + 1) :=
  graph (Dom (Slot K) (K * width K) n) (scope lookup)
    (copies _ _ (weight lookup (cost src dst d D) (unary (p := p) src dst d)))
    (Fintype.equivFinOfCardEq factor_count)

set_option maxHeartbeats 1600000 in
theorem graph_residue (hn : K + ((∑ t, D t) + ∑ e, d e) ≤ n) :
    (mcliqueCount (queryGraph src dst d D n p) : ZMod p) = residue src dst d D p := by
  let legal (x : Slot K → Fin (n+1)) := ∀ i, (x i).val ≤ mass src dst d i
  let e := (Equiv.sumArrowEquivProdArrow (Slot K) (Fin (K * width K+1)) (Fin (n+1))).symm
  rw [queryGraph, ← graph_count, residue_count _ _ _ (covers lookup), ← Equiv.sum_comp e,
    Fintype.sum_prod_type]
  change (∑ x : Slot K → Fin (n+1), ∑ q : Fin (K * width K+1) → Fin (n+1),
    ∏ f, weight lookup (cost src dst d D) (unary (p := p) src dst d) f
      (restrict (Dom (Slot K) (K * width K) n) (scope lookup) (Sum.elim x q) f)) = _
  simp_rw [ChainFactors.product]
  rw [← sum_subset (filter_subset legal univ)]
  · unfold residue
    apply sum_bij (fun x _ i => (x i).val)
    · intro x hx
      exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le
        ((mem_filter.mp hx).2 i))
    · intro x _ y _ h
      exact funext fun i => Fin.ext (congrFun h i)
    · intro h hh
      have ok (i) := Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hh i))
      have le (i) : mass src dst d i ≤ n := by
        have a := single_le_sum (f := mass src dst d) (fun _ _ => Nat.zero_le _) (mem_univ i)
        rw [total_mass] at a
        omega
      exact ⟨fun i => ⟨h i, Nat.lt_succ_of_le ((ok i).trans (le i))⟩,
        mem_filter.mpr ⟨mem_univ _, ok⟩, rfl⟩
    · intro x hx
      have ok := (mem_filter.mp hx).2
      obtain ⟨q, hq, uniq⟩ := registers src dst d D x ok hn
      rw [sum_eq_single q, ite_eq_left hq, Fintype.prod_sum_type]
      · simp only [Sum.elim_inl, Sum.elim_inr, unary]
        rw [prod_comm, monoDen]
        congr 1
        · exact prod_congr rfl fun i _ => ite_eq_left (ok i)
        refine prod_congr rfl fun t _ => ?_
        rw [prod_ite_eq', ite_eq_left (mem_univ _)]
        exact congrArg (fun a : ℕ => (a : ZMod p)⁻¹) (register_value src dst d D x q hq t)
      · exact fun y _ ne => ite_eq_right fun hy => ne (uniq y hy)
      · simp
  · intro x _ hx
    obtain ⟨i, hi⟩ := not_forall.mp (show ¬ legal x by simpa using hx)
    refine sum_eq_zero fun q _ => ?_
    split
    · exact prod_eq_zero (mem_univ (Sum.inl i)) (by simp [unary, hi])
    · rfl

end
end HasseStarForest.IntervalGrouping
