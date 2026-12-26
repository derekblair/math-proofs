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
    (bankOrder_length _ _ _).trans (by gcongr <;> omega)
  unfold operandCost operandCap levelCost bankLength prepareLevelCost countLevelCost
    releaseCost discardCost sweepTime emitCost finishCellCost Div.ticks
  dsimp only
  gcongr <;> omega

private def PolynomialCost (t : Input → ℕ) : Prop :=
  ∃ (f : ℕ → ℕ) (d : ℕ), Nat.Primrec f ∧
    ∀ I k, hasCoverAtMost I k → t I ≤ f k * ((encodeInput I).length+1)^d

private theorem fixedCost (n : ℕ) : PolynomialCost (fun _ => n) :=
  ⟨fun _ => n,0,Nat.Primrec.const n,fun _ _ _ => by simp⟩

private theorem addCost {t v : Input → ℕ} (a : PolynomialCost t) (b : PolynomialCost v) :
    PolynomialCost (fun I => t I + v I) := by
  obtain ⟨f,d,p,h⟩ := a
  obtain ⟨g,e,q,j⟩ := b
  refine ⟨_,max d e,plus p q,?_⟩
  intro I k hk
  rw [Nat.add_mul]
  exact Nat.add_le_add (raise (h I k hk) (Nat.succ_pos _) (le_max_left _ _))
    (raise (j I k hk) (Nat.succ_pos _) (le_max_right _ _))

private theorem mulCostBound {t v : Input → ℕ} (a : PolynomialCost t) (b : PolynomialCost v) :
    PolynomialCost (fun I => t I * v I) := by
  obtain ⟨f,d,p,h⟩ := a
  obtain ⟨g,e,q,j⟩ := b
  refine ⟨_,d+e,HasseCounting.times p q,?_⟩
  intro I k hk
  rw [pow_add,Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul (h I k hk) (j I k hk)

private theorem coreCost {f : ℕ → ℕ} (p : Nat.Primrec f) (mono : Monotone f) :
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

private theorem operandTime_bound (b : LocalBudget) : PolynomialCost (operandTime b) := by
  have pc : PolynomialCost b.time := ⟨b.factor,b.degree,b.prim,b.bound⟩
  have pw : PolynomialCost width := ⟨_,3,Reader.width_primitive,fun I _ hk => Reader.width_bound I hk⟩
  have pn : PolynomialCost (fun I => I.n) := by
    refine ⟨_,1,Nat.Primrec.const 1,?_⟩
    intro I k _
    rw [input_length,pow_one,Nat.one_mul]
    omega
  have m := plus (HasseCounting.times (Nat.Primrec.const 4) Nat.Primrec.id) (Nat.Primrec.const 2)
  have h := HasseCounting.times (Nat.Primrec.const 2) Nat.Primrec.id
  have a := plus h (Nat.Primrec.const 1)
  have r := plus h (HasseCounting.times a a)
  have pm := coreCost m (by intro i j hij; omega)
  have pr : PolynomialCost (fun I => types (2*(Exec.core I).length)) :=
    coreCost (f := fun k => types (2*k)) r (by intro i j hij; unfold types; gcongr)
  have po : PolynomialCost (fun I => (4*(Exec.core I).length+2+1)^(types (2*(Exec.core I).length))) :=
    coreCost (f := fun k => (4*k+2+1)^(types (2*k))) (power (plus m (Nat.Primrec.const 1)) r)
      (by intro i j hij; unfold types; gcongr <;> omega)
  unfold operandTime operandCap prepareLevelCost countLevelCost releaseCost discardCost
    sweepTime emitCost finishCellCost Div.ticks
  dsimp only
  with_reducible repeat' first
    | exact pc
    | exact pw
    | exact pn
    | exact pm
    | exact pr
    | exact po
    | exact fixedCost _
    | apply addCost
    | apply mulCostBound

noncomputable def operandBudget (b : LocalBudget) : LocalBudget := by
  let f := Classical.choose (operandTime_bound b)
  have ex := Classical.choose_spec (operandTime_bound b)
  exact ⟨operandTime b,f,Classical.choose ex,(Classical.choose_spec ex).1,
    (Classical.choose_spec ex).2⟩

end HasseCounting.Stack.SampleSweep
