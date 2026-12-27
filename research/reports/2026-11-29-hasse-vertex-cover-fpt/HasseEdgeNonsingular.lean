import HasseEdgeSelections
import HasseEdgeSurcharge

/-! The six-by-two test supplies all local minors for the one-edge
successor system. Carry nonsingularity through the change of row
order and back to the integer determinant used in the clock. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open Grid Minor SystemTables CoMoMRecursiveEvaluator CoMoMSquareSystem
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

theorem edge_inactive_test (t : ℕ) (ht : 2 ≤ t) :
    Exec.test (fun k j => (coefficients 6 2 2 t k j : ℚ)) = true := by
  let E := 1 + t * 6^2
  let W := (2+1).factorial * E^(2+1)
  have bound : ∀ q < 6, ∀ p < 2, |pt (acceptZ 2) powerZ t q p| ≤ (E : ℤ) := by
    intro q hq p hp
    unfold pt
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg t)]
    unfold E
    push_cast
    exact add_le_add (acceptZ_abs 2 q p)
      (mul_le_mul_of_nonneg_left (powerZ_abs hq hp) (Int.natCast_nonneg t))
  have pos : 1 ≤ E := by unfold E; omega
  have room : (2+1).factorial * E^(2+1) < 2^W := Nat.lt_two_pow_self
  have align (k : Fin 6) (j : Alphabet 2) :
      (coefficients 6 2 2 t k j : ℚ) =
        (pt (acceptZ 2) powerZ t k (Exec.number 2 j) : ℚ) := by
    rw [coefficients, sampleEntry, pt, mul_comm]
  exact (test_iff_minorsBad (Equiv.refl (Fin 6)) (Exec.number 2) (pt (acceptZ 2) powerZ t)
    (fun k j => (coefficients 6 2 2 t k j : ℚ)) align bound pos room).mpr
    (edge_two_cols t W E ht bound pos room)

/-- This uses no grid retention or system sign certificate. -/
theorem edge_det_ne (t : ℕ) (ht : 2 ≤ t) : edgeDet t ≠ 0 := by
  let d := coefficients 6 2 2 t
  let D := fun k j => (d k j : ℚ)
  let m := fun _ : Fin 6 => (1 : ℕ)
  let e := squareIndexEquiv (Alphabet 2) (Fin 6)
  let f := (columnIndex 6 2).trans (rowIndex 6 2 (by decide)).symm
  let A : Matrix _ _ ℤ := Matrix.of fun i j => FrameSolve.entry d m j (e i)
  let B := squareSystemMatrix D (fun k => (m k : ℚ))
  have test : Exec.test D = true := edge_inactive_test t ht
  have nonsingular : B.det ≠ 0 := squareSystemMatrix_det_ne_zero D (fun k => (m k : ℚ))
    (by simp [m]) (fun T _ _ => (Exec.test_iff D).mp test T)
  have cast : (A.det : ℚ) = B.det := FrameSolve.det_cast A B
    (fun i j => FrameSolve.entry_eq D d m (fun _ _ => rfl) j (e i))
  have nz : A.det ≠ 0 := by
    intro zero
    rw [zero, Int.cast_zero] at cast
    exact nonsingular cast.symm
  let x : Unknown (Alphabet 2) (Fin 6) := (0, ⟨fun _ => 0, by simp [CoMoMContraction.deg]⟩)
  rw [edgeDet, baseDet_eq]
  rcases FrameSolve.commonSign (FrameSolve.entry d m) (fun _ => 0) x f e with ⟨h,_⟩ | ⟨h,_⟩
  · exact fun zero => nz (h.symm.trans zero)
  · exact fun zero => (neg_ne_zero.mpr nz) (h.symm.trans zero)

end HasseCounting.Stack.SampleSweep.Segment
