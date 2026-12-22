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


/-- The old two-slot recurrence yields a factorial-scaled integer. The new
sample bank uses its exact quotient, including when there are no labels. -/
theorem empty_numerator (I : Input) (j t : ℕ) (h : Points.order I j = List.nil)
    (ht : t ∈ Reader.retained I) :
    PointEval.Two.numerator (PointEval.Two.entries t) I.n =
      numerator I j t * (I.n.factorial : ℤ) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ht
  have hk : hasCoverAtMost I (Exec.core I).length := by
    refine ⟨selected I,selected_cover I,?_⟩
    rw [(Exec.core_perm I).length_eq,Finset.length_toList,chosen,Finset.card_map]
  have hv := (Reader.sample_pair I j i hi hk).1
  rw [div_one] at hv
  have he := hv.trans (PointEval.Two.round_value I j (Reader.sample I i) h)
  have hf : (I.n.factorial : ℚ) ≠ 0 := by positivity
  have eq := ((eq_div_iff hf).mp he).symm
  have result : PointEval.Two.numerator (PointEval.Two.entries (Reader.sample I i)) I.n =
      numerator I j (Reader.sample I i) * (I.n.factorial : ℤ) := by
    change _ = (Reader.value I j i).num * _
    exact_mod_cast eq
  have hs : Reader.sample I i = (Reader.retained I)[i] := by
    simp [Reader.sample, List.getD, hi]
  rw [hs] at result
  exact result

end HasseCounting.Stack.SampleSweep
