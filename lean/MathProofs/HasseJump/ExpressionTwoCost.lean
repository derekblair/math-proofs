import MathProofs.HasseJump.ExpressionTwoExact

/-! # Charging both expression branches for fixed reserve constants

No assumption on the least palette or the numbering is needed for the
polynomial bound on discovery. Evaluation has a separate palette cost.
-/

namespace HasseJump.Clique.Search.Two
open HasseTreedepth Param Frontier.Exact
open Slots.Syntax (Within)

variable {M : CostModel} (L e : ℕ) (d : Bool)

theorem pts_size : PTS M size := by
  have n : PTS M fun q : Parts.Index => (Profiles.quotient (Parts.part q.1 q.2)).code.N :=
    (Parts.pts_part.comp Profiles.pts_quotient).comp (pts_posetCode.comp pts_N)
  exact pts_maxList (PTS.map₂ (F := fun p i => (Profiles.quotient (Parts.part p i)).code.N)
    (PTS.range' (pts_posetCode.comp pts_N)) n)

theorem pts_reserve : PTS M (reserve L e) :=
  (PTS.const (ceiling L)).mul (((pts_posetCode.comp pts_N).add (PTS.const 1)).pow e)

theorem pts_test : PTS M (test L e) := by
  have r : PTS M size := pts_size
  have a := District.pts_shrink (pts_reserve L e) (r.add (PTS.const 2)) r
  have k := r.add (PTS.const 1)
  exact PTS.le' (PTS.const 1) (District.pts_shrink a (PTS.const 2) (k.mul k))

theorem pts_input : PTS M (input L e) :=
  PTS.cond' (pts_test L e) PTS.ident (PTS.const (⟨PosetCode.empty,PosetCode.isPoset_empty⟩ : Poset))

theorem pts_exact_branch : PTS M fun p => Parts.assemble d (input L e p) := by
  have a : Within M csize (input L e) := pts_input L e
  have n : PTS M fun p : Poset => p.code.N := pts_posetCode.comp pts_N
  have b := (pts_reserve L e).add n
  refine a.comp (Parts.assemble_time M d) (b.2.mono fun p => ?_)
  exact (allowed L e d p).trans (by rw [csize_nat]; exact Nat.le_succ _)

theorem pts_discover : PTS M (discover L e d) :=
  PTS.cond' (pts_test L e) (pts_exact_branch L e d) Band.pts_discover

theorem pts_accepts : PTS M fun q : Poset × ℕ => accepts L e d q.1 q.2 :=
  PTS.le' (PTS.fst.comp (pts_discover L e d)).fst' PTS.snd

end HasseJump.Clique.Search.Two
