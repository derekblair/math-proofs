import MathProofs.HasseJump.SignedActiveCost

/-! # The number of endpoints of nonnegative covers as parameter -/

namespace HasseJump.Clique.Active
open HasseTreedepth Param CountProgram
open Targets (Source)

def allowance (a : ℕ) := (a+a*a+2)^(73*(a+a*a+1))

theorem width_le (x : Source) : treewidth (HasseAdj (reduce x).1.code.rel) ≤
    amount x + amount x * amount x := by
  let G := HasseAdj (reduce x).1.code.rel
  have h := treewidthLE_of_treedepth (treedepthLE_card G)
  refine (Nat.sInf_le (s := {t | TreewidthLE G t}) h).trans ?_
  rw [Fintype.card_fin]
  exact (Nat.sub_le _ _).trans (size x)

theorem allowance_le (x : Source) : Guarded.factor (reduce x).1 ≤ allowance (amount x) := by
  have h := width_le x
  unfold Guarded.factor allowance
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 73 (Nat.succ_le_succ h)))

def byEndpoints : Parameterized where
  I := Job
  size := Biclique.measure
  param := fun u => amount u.1

theorem deliver_time (M : CostModel) :
    ∃ (t : Job → ℕ) (C e : ℕ), M.Runs deliver t ∧ ∀ u,
      t u + csize (deliver u) ≤ C * ((allowance (amount u.1)+1) *
        (Biclique.measure u+1))^e := by
  obtain ⟨⟨t,run,a⟩,b⟩ := deliver_cost M
  obtain ⟨C,e,le⟩ := a.add b
  refine ⟨t,C,e,run,fun u => (le u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  have := allowance_le u.1
  rw [cost,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem deliver_fpt (M : CostModel) :
    ∃ t, M.Runs deliver t ∧ FPTBound byEndpoints (fun u => t u + csize (deliver u)) := by
  obtain ⟨t,C,e,run,bound⟩ := deliver_time M
  refine ⟨t,run,fun a => C*(allowance a+1)^e,e,fun u => ?_⟩
  simpa only [byEndpoints,mul_pow,Nat.mul_assoc] using bound u

theorem palette_time (M : CostModel) :
    ∃ (t : Job → ℕ) (e : ℕ), M.Runs deliver t ∧
      ∀ h : ℕ → ℕ, ∃ f : ℕ → ℕ, ∀ u : Job,
        amount u.1 ≤ h (Search.coverWidth u.1.1) →
        t u + csize (deliver u) ≤ f (Search.coverWidth u.1.1) * (Biclique.measure u + 1)^e := by
  obtain ⟨t,run,g,e,bound⟩ := deliver_fpt M
  refine ⟨t,e,run,fun h => ⟨fun k => Param.sup g (h k),fun u small => ?_⟩⟩
  exact (bound u).trans (Nat.mul_le_mul_right _ (Param.le_sup g small))

end HasseJump.Clique.Active
