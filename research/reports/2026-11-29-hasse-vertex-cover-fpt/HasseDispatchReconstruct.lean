import HasseDispatchPlacement
import HasseLagrangeSigns

/-! Reconstruction from the forty-nine unit records. The sum of the
Lagrange basis is one. This avoids evaluating any of the unreduced
pairs at the physical word width. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

/-- Interpolation on a nonempty set of distinct points preserves the
constant one, with the difference convention used by the stack code. -/
theorem unit_value (t : ℕ → ℕ) (k : ℕ) (pos : 0 < k)
    (inj : ∀ i < k, ∀ j < k, t i = t j → i = j) :
    Lagrange.lagrange t (fun _ => 1) 1 k = ((1 : ℤ) : ℚ) := by
  have unique : Set.InjOn (fun i => (t i : ℚ)) (Finset.range k : Finset ℕ) := by
    intro i hi j hj h
    exact inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) (Nat.cast_injective (R := ℚ) h)
  have basis := _root_.Lagrange.sum_basis unique ⟨0, Finset.mem_range.mpr pos⟩
  have value := congrArg (Polynomial.eval (0 : ℚ)) basis
  rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at value
  rw [Int.cast_one, ← value, Lagrange.lagrange]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Int.cast_one, div_one, one_mul, _root_.Lagrange.basis, Polynomial.eval_prod,
    Finset.erase_eq, Lagrange.lagNum, Lagrange.lagDen, Lagrange.others]
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [_root_.Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, zero_sub]
  rw [div_eq_mul_inv, ← neg_sub (t j : ℚ) (t i : ℚ), inv_neg, neg_mul_neg, mul_comm]

private theorem lag_injective : Function.Injective lag := by
  let back : Bus → Lagrange.Reg
    | .work (.reg .idx) => .cnt
    | .work (.reg .tab) => .tab
    | .work (.reg .den) => .den
    | .work (.reg .pw) => .pw
    | .work (.lag u) => u
    | _ => .cnt
  exact Function.LeftInverse.injective (g := back) (by intro u; cases u <;> rfl)

private theorem reconstruct_aux (w : ℕ) (hw : 2 ≤ w+1)
    (wide : Lagrange.lagBits 49 6 0 + 2 ≤ w+1) :
    Runs (Lagrange.lagrangeFlow lag (.work .wd) (.work .out))
      (wire.embed seed (table [0] w)) (Function.update seed (.work .out) (enc 2 1))
      (Lagrange.positiveTicks 49 (w+1) 2) := by
  let t := Reader.point (fun _ => true) 49
  let k := (Reader.kept (fun _ => true) 49).length
  have hk : k = 49 := by unfold k; decide +kernel
  have inj : ∀ i < k, ∀ j < k, t i = t j → i = j :=
    fun _ hi _ hj h => Reader.point_inj hi hj h
  have hval := unit_value t k (by omega) inj
  have bound : ∀ j < k, (t j : ℤ) ≤ (49 : ℕ) := by
    intro j hj
    have mem : t j ∈ Reader.kept (fun _ => true) 49 := by
      unfold t Reader.point
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    obtain ⟨i, hi, _, he⟩ := Reader.mem_kept.mp mem
    omega
  have h₁ : 1 ≤ w+1 := by omega
  have h₂ : 2 ≤ w+1 := by omega
  have run := Points.lagrangeFlow_runs_of lag lag_injective h₁ h₂ hval (by decide) inj
    (by decide) (by decide) (A := 1) (G := 49) (β := 0) (g := 6)
    (fun _ _ => by decide) (by decide) bound (by decide) (by decide) (by decide)
    (by rw [hk]; exact wide)
    (s := wire.embed seed (table [0] w)) (wd := .work .wd) (out := .work .out)
    (by intro x; cases x <;> decide) (by intro x; cases x <;> decide)
    rfl rfl rfl rfl (by
      intro x hx
      cases x <;> first | exact False.elim (hx (by decide)) | rfl) rfl rfl
  refine run.run.congr ?_ ?_
  · funext x
    cases x with
    | work y =>
      cases y with
      | reg u => cases u <;> rfl
      | _ => rfl
    | _ => rfl
  · rw [Lagrange.positiveTicks_exact t (fun _ => 1) k (w+1) 2 inj h₁ h₂
        (v := 1) (by decide) hval, hk]

theorem reconstruct :
    Runs (Lagrange.lagrangeFlow lag (.work .wd) (.work .out))
      (wire.embed seed (table [0] pad)) (Function.update seed (.work .out) (enc 2 1))
      53742248825462111908385802131601320 := by
  have run := reconstruct_aux pad (by decide) (by decide +kernel)
  exact run.congr rfl (by decide +kernel)

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
