import MathProofs.HasseJump.AnnotationRouteTape
import MathProofs.HasseJump.OrientTime
import MathProofs.HasseJump.CertificateCost

/-! # Cost of one block and of reading the leaf positions -/

namespace HasseJump.Clique.Verifier.Routes
open HasseTreedepth Param
open Slots.Syntax.Orientation (Frame Stack pts_digit pts_advance)

variable {M : CostModel} {A : Type} [Code A] {N X I : A → ℕ}
  {U V : A → Frame} {C : A → List ℕ}

theorem pts_select (n : PTS M N) (f : A → Pair → Bool)
    (test : PTS M fun x : A × Pair => f x.1 x.2) :
    PTS M fun a => select (N a) (f a) := by
  have xs := PTS.range' n
  exact PTS.map₂ (F := fun a (e : Pair) => e.1*N a + e.2)
    (PTS.filter₂ (P := f) (PTS.product' xs xs) test)
    ((PTS.snd.fst'.mul (pts_up n)).add PTS.snd.snd')

theorem pts_leaves (n : PTS M N) (v : PTS M X) :
    PTS M fun a => leaves (N a) (X a) := by
  have ins := pts_select n (fun a => incoming (X a))
    ((PTS.eq' PTS.snd.fst' (pts_up v)).not'.and' (PTS.eq' PTS.snd.snd' (pts_up v)))
  have outs := pts_select n (fun a => outgoing (X a))
    ((PTS.eq' PTS.snd.snd' (pts_up v)).not'.and' (PTS.eq' PTS.snd.fst' (pts_up v)))
  exact PTS.cons' ((v.add (PTS.const 1)).pair ins)
    (PTS.cons' ((PTS.const 0).pair outs) (PTS.const []))

theorem pts_has (us : PTS M U) (x : PTS M X) (i : PTS M I) :
    PTS M fun a => has (U a) (X a) (I a) :=
  pts_anyB (F := fun z : A × Pair =>
    decide (z.2.1 = X z.1) && decide (z.2.2 = I z.1)) us
    ((PTS.eq' PTS.snd.fst' (pts_up x)).and' (PTS.eq' PTS.snd.snd' (pts_up i)))

theorem pts_grid (n : PTS M N) (cs : PTS M C) (us : PTS M U) (vs : PTS M V) :
    PTS M fun a => grid (N a) (C a) (U a) (V a) := by
  have one : PTS M fun q : (A × Pair) × Pair =>
      rectangle (U q.1.1) (V q.1.1) q.1.2 q.2 :=
    (pts_has (pts_up (pts_up us)) PTS.snd.fst' PTS.fst.snd'.fst').and'
      (pts_has (pts_up (pts_up vs)) PTS.snd.snd' PTS.fst.snd'.snd')
  exact PTS.map₂ (F := fun a ij => (0,select (N a) (rectangle (U a) (V a) ij)))
    (PTS.product' cs cs) ((PTS.const 0).pair
      (pts_select (pts_up n) (fun q : A × Pair => rectangle (U q.1) (V q.1) q.2) one))

theorem pts_block : PTS M fun q : Env × Stack × Slots.Syntax.Compiler.Node => block q.1 q.2.1 q.2.2 := by
  have e : PTS M fun q : Env × Stack × Slots.Syntax.Compiler.Node => q.1 := PTS.fst
  have fs : PTS M fun q : Env × Stack × Slots.Syntax.Compiler.Node => q.2.1 := PTS.snd.fst'
  have op : PTS M fun q : Env × Stack × Slots.Syntax.Compiler.Node => q.2.2.2 := PTS.snd.snd'.snd'
  have l := PTS.getD' fs (PTS.const 1) []
  have r := PTS.getD' fs (PTS.const 0) []
  exact PTS.cond' (PTS.eq' op.fst' (PTS.const 1)) (pts_leaves e.fst' op.snd'.snd')
    (PTS.cond' (PTS.eq' op.fst' (PTS.const 2))
      (PTS.append' (pts_grid e.fst' e.snd' l r) (pts_grid e.fst' e.snd' r l)) (PTS.const []))

theorem pts_step : PTS M fun q : Env × (Stack × Rows) × Slots.Syntax.Compiler.Node => step q.1 q.2.1 q.2.2 := by
  have q : PTS M fun q : Env × (Stack × Rows) × Slots.Syntax.Compiler.Node => q := PTS.ident
  have localData := q.snd'.fst'.fst'.pair q.snd'.snd'
  exact (localData.comp pts_advance).pair (PTS.append' q.snd'.fst'.snd'
    ((q.fst'.pair localData).comp pts_block))

theorem pts_read : PTS M fun q : ℕ × Rows => read q.1 q.2 := by
  have ts : PTS M fun q : ℕ × Rows => q.2.map Prod.fst := PTS.map₂ PTS.snd PTS.snd.fst'
  have qs : PTS M fun q : ℕ × Rows => Slots.questions (List.range q.1) :=
    PTS.product' (PTS.range' PTS.fst) (PTS.const [false,true])
  have pos := PTS.map₂ (F := fun (q : ℕ × Rows) (p : ℕ × Bool) =>
    (q.2.map Prod.fst).idxOf (p.1+1) + p.2.toNat) qs
    ((Certificate.pts_idx (pts_up ts) (PTS.snd.fst'.add (PTS.const 1))).add
      (pts_digit PTS.snd.snd'))
  exact (PTS.map₂ (F := fun (_ : ℕ × Rows) (row : ℕ × List ℕ) => row.2)
    PTS.snd PTS.snd.snd').pair pos

end HasseJump.Clique.Verifier.Routes
