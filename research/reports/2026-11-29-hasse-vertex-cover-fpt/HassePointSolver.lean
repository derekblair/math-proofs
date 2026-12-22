import HasseScale

/-! The evaluation stage now needs only a bounded single-sample solver. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT

structure Solver where
  solve : Flow Reg
  time : Input → ℕ
  point : ∀ I j, j < Loop.rounds I → Loop.valid I j = true →
    Kernel solve (context I j) (width I) (Reader.retained I).length
      (Reader.retained I) (numerator I j) (time I)
  multiplier : ℕ → ℕ
  prim : Nat.Primrec multiplier
  degree : ℕ
  bound : ∀ I k, hasCoverAtMost I k →
    time I ≤ multiplier k * ((encodeInput I).length+1)^degree

noncomputable def Solver.programs (s : Solver) : Programs where
  prepare := prepare
  solve := s.solve
  prepTime := prepTime
  solveTime := s.time
  prep := prepare_correct
  point := s.point
  multiplier := fun k => prepFactor k + s.multiplier k
  prim := plus prepFactor_prim s.prim
  degree := max 3 s.degree
  bound := by
    intro I k hk
    rw [Nat.add_mul]
    have pos : 0 < (encodeInput I).length + 1 := Nat.succ_pos _
    exact Nat.add_le_add
      ((prep_bound I hk).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right pos (le_max_left _ _))))
      ((s.bound I k hk).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right pos (le_max_right _ _))))

theorem headline_of_solver (s : Solver) : HasseCoverCountingFPT :=
  headline s.programs

end HasseCounting.Stack.SampleSweep
