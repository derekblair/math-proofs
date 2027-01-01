import MathProofs.HasseJump.AnnotationFillTime

/-! # One generator and one interpreter for variable palettes

The running time of the generator can grow arbitrarily with the palette.
It is charged once, before interpreting the named expression.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
open HasseTreedepth Param

open Binary (Word)

theorem generate_runs (M : CostModel) : ∃ t, M.Runs generate t := by
  have test : PTS M fun k : ℕ => decide (k = 0) := PTS.eq' PTS.ident (PTS.const 0)
  obtain ⟨_,check⟩ := can_pts test
  obtain ⟨_,fixed⟩ := M.const (α := ℕ) (generate 0)
  obtain ⟨_,build⟩ := (can_pool M).comp (can_pts pts_fill)
  refine ⟨_,M.of_eq (M.branch check fixed build) ?_⟩
  intro k
  change generate k = (bif decide (k = 0) then generate 0 else fill (pool k))
  by_cases h : k = 0
  · subst k
    rfl
  · letI : NeZero k := ⟨h⟩
    rw [decide_eq_false h,Bool.cond_false,fill_eq]

theorem uniform_queries (M : CostModel) :
    FPTComputable M (byPalette (Word × List ℕ)) (supplied generate columns) ∧
    FPTComputable M (byPalette (ℕ × Word)) (supplied generate rank) ∧
    FPTComputable M (byPalette (ℕ × Word)) (supplied generate seek) ∧
    FPTComputable M (byPalette Word) (supplied generate solve) := by
  obtain ⟨_,gen⟩ := generate_runs M
  exact queries_fpt gen

theorem uniform_solver (M : CostModel) :
    ∃ F : ℕ × Routes.Input × Word → Answer, FPTComputable M (byPalette Word) F ∧
      ∀ (k : ℕ) [NeZero k] (q : Dense.Input k) (i : Word),
        F (k,Dense.route q,i) = Dense.solve (q,i) := by
  obtain ⟨_,gen⟩ := generate_runs M
  exact solver_fpt generate_good gen

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
