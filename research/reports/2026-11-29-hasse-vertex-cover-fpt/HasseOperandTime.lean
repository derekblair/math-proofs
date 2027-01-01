import HasseOperandPlan
import HasseLocalLevels

/-! Bound preparation, all levels, both divisions and cleanup in terms
of the cost of one operand trace. The only variable exponent in the
offset sweep is applied to a function of the core length alone. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def operandCap (M r w l c : ℕ) :=
  let W := w+1
  let level := sweepTime M r (emitCost M W (c + finishCellCost w)) +
    (3*((M+1)^r*M*W)+2+1) + 1
  prepareLevelCost w l + (l*level + 1 + (c + (7*w+13) + (finishCellCost w + releaseCost M r W l)))

theorem bankOrder_length (M r j : ℕ) : (bankOrder M r j).length ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [bankOrder]
    split
    · rw [List.length_cons]; omega
    · omega

theorem operandCap_bound {M r w l c M' r' w' l' : ℕ}
    (hm : M ≤ M') (hr : r ≤ r') (hw : w ≤ w') (hl : l ≤ l') :
    operandCost M r w l c ≤ operandCap M' r' w' l' c := by
  have len : (bankOrder M r ((M+1)^r)).length ≤ (M'+1)^r' :=
    (bankOrder_length _ _ _).trans (by gcongr; omega)
  unfold operandCost operandCap levelCost bankLength prepareLevelCost countLevelCost
    releaseCost discardCost sweepTime emitCost finishCellCost Div.ticks
  dsimp only
  gcongr <;> omega

-- Keep the exponent as data. Eliminating an existential with choice
-- would hide the degree when we instantiate the concrete operand program.
private structure PolynomialCost (t : Input → ℕ) where
  factor : ℕ → ℕ
  degree : ℕ
  prim : Nat.Primrec factor
  bound : ∀ I k, hasCoverAtMost I k → t I ≤ factor k * (I.n+1)^degree

private def fixedCost (n : ℕ) : PolynomialCost (fun _ => n) :=
  ⟨fun _ => n,0,Nat.Primrec.const n,fun _ _ _ => by simp⟩

private def addCost {t v : Input → ℕ} (a : PolynomialCost t) (b : PolynomialCost v) :
    PolynomialCost (fun I => t I + v I) := by
  refine ⟨_,max a.degree b.degree,plus a.prim b.prim,?_⟩
  intro I k hk
  rw [Nat.add_mul]
  exact Nat.add_le_add (raise (a.bound I k hk) (Nat.succ_pos _) (le_max_left _ _))
    (raise (b.bound I k hk) (Nat.succ_pos _) (le_max_right _ _))

private def mulCostBound {t v : Input → ℕ} (a : PolynomialCost t) (b : PolynomialCost v) :
    PolynomialCost (fun I => t I * v I) := by
  refine ⟨_,a.degree+b.degree,HasseCounting.times a.prim b.prim,?_⟩
  intro I k hk
  rw [pow_add,Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul (a.bound I k hk) (b.bound I k hk)

private def coreCost {f : ℕ → ℕ} (p : Nat.Primrec f) (mono : Monotone f) :
    PolynomialCost (fun I => f (Exec.core I).length) := by
  refine ⟨_,0,p.comp (HasseCounting.times (Nat.Primrec.const 2) Nat.Primrec.id),?_⟩
  intro I k hk
  rw [pow_zero,Nat.mul_one]
  change f (Exec.core I).length ≤ f (2*k)
  apply mono
  rw [(Exec.core_perm I).length_eq,Finset.length_toList]
  exact chosen_le hk

noncomputable def operandTime (b : LocalBudget) (I : Input) :=
  let h := (Exec.core I).length
  operandCap (4*h+2) (types (2*h)) (width I) I.n (b.time I)

private theorem fixed_degree (n : ℕ) : (fixedCost n).degree = 0 := rfl

private theorem add_degree {t v : Input → ℕ} (a : PolynomialCost t) (b : PolynomialCost v) :
    (addCost a b).degree = max a.degree b.degree := rfl

private theorem mul_degree {t v : Input → ℕ} (a : PolynomialCost t) (b : PolynomialCost v) :
    (mulCostBound a b).degree = a.degree + b.degree := rfl

-- Compute the degree before substituting the concrete width and core
-- functions. Their values are irrelevant to the exponent calculation.
section
variable {c w n m r : Input → ℕ}
  (pc : PolynomialCost c) (pw : PolynomialCost w) (pn : PolynomialCost n)
  (pm : PolynomialCost m) (pr : PolynomialCost r)
  (po : PolynomialCost (fun I => (m I+1)^(r I)))

local infixl:65 " +ₚ " => addCost
local infixl:70 " *ₚ " => mulCostBound
local notation "F" => fixedCost

private def sweepCost {t : Input → ℕ} (p : PolynomialCost t) :=
  (F 2 *ₚ pr +ₚ F 2 +ₚ (pr *ₚ (F 2 *ₚ pm +ₚ F 4) +ₚ F 1)) +ₚ
    (po *ₚ (p +ₚ F 6 *ₚ (pr *ₚ pm) +ₚ F 2 *ₚ pr +ₚ F 7 +ₚ
      pr *ₚ (F 2 *ₚ (pm +ₚ F 1) +ₚ F 6) +ₚ F 5) +ₚ F 1 +ₚ (pr *ₚ pm +ₚ pr +ₚ F 1))

private def capCost :=
  let W := pw +ₚ F 1
  let finish := F 15 *ₚ (pw +ₚ F 2) +ₚ (W *ₚ (F 4 *ₚ W +ₚ F 5) +ₚ F 1) +ₚ (F 2 *ₚ W +ₚ F 2)
  let emit := F 2 *ₚ pm +ₚ F 2 +ₚ (pm *ₚ (pc +ₚ finish +ₚ (F 4 *ₚ W +ₚ F 3) +ₚ F 1) +ₚ F 1)
  let level := sweepCost pm pr po emit +ₚ (F 3 *ₚ (po *ₚ pm *ₚ W) +ₚ F 2 +ₚ F 1) +ₚ F 1
  let prepare := F 12 *ₚ pw +ₚ F 24 +ₚ ((pn +ₚ F 1) *ₚ (F 12 *ₚ pw +ₚ F 28) +ₚ F 1 +ₚ (W +ₚ F 1))
  let drain := W *ₚ F (1+1) +ₚ W +ₚ F 2
  let discard := pm *ₚ (drain +ₚ F 1) +ₚ pm +ₚ F 2
  let release := pn +ₚ F 1 +ₚ (sweepCost pm pr po discard +ₚ drain)
  prepare +ₚ (pn *ₚ level +ₚ F 1 +ₚ (pc +ₚ (F 7 *ₚ pw +ₚ F 13) +ₚ (finish +ₚ release)))

set_option maxHeartbeats 500000 in
private theorem cap_degree
    (hw : pw.degree = 3) (hn : pn.degree = 1) (hm : pm.degree = 0)
    (hr : pr.degree = 0) (ho : po.degree = 0) (hc : pc.degree = 6) :
    (capCost pc pw pn pm pr po).degree = 7 := by
  simp only [capCost, sweepCost, add_degree, mul_degree, fixed_degree, hw, hn, hm, hr, ho, hc]
  norm_num

end

private noncomputable def operandTime_bound (b : LocalBudget) :
    { p : PolynomialCost (operandTime b) // b.degree = 6 → p.degree = 7 } := by
  let pc : PolynomialCost b.time := ⟨b.factor,b.degree,b.prim,b.bound⟩
  let pw : PolynomialCost width := ⟨_,3,Reader.width_primitive,fun I _ hk => Reader.width_labels I hk⟩
  let pn : PolynomialCost (fun I => I.n) := by
    refine ⟨_,1,Nat.Primrec.const 1,?_⟩
    intro I k _
    rw [pow_one,Nat.one_mul]
    omega
  have m := plus (HasseCounting.times (Nat.Primrec.const 4) Nat.Primrec.id) (Nat.Primrec.const 2)
  have h := HasseCounting.times (Nat.Primrec.const 2) Nat.Primrec.id
  have a := plus h (Nat.Primrec.const 1)
  have r := plus h (HasseCounting.times a a)
  let pm : PolynomialCost (fun I => 4*(Exec.core I).length+2) :=
    coreCost (f := fun k => 4*k+2) m (by intro i j hij; change 4*i+2 ≤ 4*j+2; omega)
  let pr : PolynomialCost (fun I => types (2*(Exec.core I).length)) :=
    coreCost (f := fun k => types (2*k)) r (by intro i j hij; dsimp only [types]; gcongr)
  let po : PolynomialCost (fun I => (4*(Exec.core I).length+2+1)^(types (2*(Exec.core I).length))) :=
    coreCost (f := fun k => (4*k+2+1)^(types (2*k))) (power (plus m (Nat.Primrec.const 1)) r)
      (by intro i j hij; dsimp only [types]; gcongr; omega)
  exact ⟨capCost pc pw pn pm pr po, cap_degree pc pw pn pm pr po rfl rfl rfl rfl rfl⟩

noncomputable def operandBudget (b : LocalBudget) : LocalBudget :=
  let c := (operandTime_bound b).val
  ⟨operandTime b,c.factor,c.degree,c.prim,c.bound⟩

/-- A sixth-degree operand bound pays for the two divisions as well.
Only iteration over the active population raises it by one. -/
theorem operandBudget_degree (b : LocalBudget) (h : b.degree = 6) :
    (operandBudget b).degree = 7 :=
  (operandTime_bound b).property h

end HasseCounting.Stack.SampleSweep
