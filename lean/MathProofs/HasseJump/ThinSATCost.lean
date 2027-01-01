import MathProofs.HasseJump.ThinDigitCost
import MathProofs.HasseTreedepth.TreeMachine

/-! # Emitting the implication and clause tables -/

namespace HasseJump.Thin.SAT
open HasseTreedepth Param Palette

variable {M : CostModel} {A : Type} [Code A]

theorem pts_copies {G B : A → ℕ} (g : PTS M G) (b : PTS M B) :
    PTS M fun x => copies (G x) (B x) := by
  have links : PTS M fun p : (ℕ × ℕ × ℕ) × ℕ =>
      link p.1.1 p.1.2.1 p.1.2.2 p.2 := by
    unfold link route
    pts
  have keys := (PTS.range' g).product' ((PTS.const (List.range 3)).product'
    (PTS.range' (b.add (PTS.const 1))))
  refine PTS.map₂ (F := fun x (e : ℕ × ℕ × ℕ) => row (B x) (link e.1 e.2.1 e.2.2)) keys ?_
  refine PTS.map₂ (F := fun (p : A × ℕ × ℕ × ℕ) v => link p.2.1 p.2.2.1 p.2.2.2 v)
    (PTS.range' ((pts_up b).add (PTS.const 1))) ?_
  exact (PTS.fst.snd'.pair PTS.snd).comp links

theorem pts_request {N B V : A → ℕ} {T : A → Clause}
    (n : PTS M N) (b : PTS M B) (t : PTS M T) (v : PTS M V) :
    PTS M fun x => request (N x) (B x) (T x) (V x) := by
  have c := v.mod (PTS.const 3)
  have lit := PTS.getD' t c (0,2)
  have bit := pts_place (PTS.const 2) (v.div (PTS.const 3)) (lit.fst'.mod b)
  have dst := (((PTS.const 3).mul (lit.fst'.div b)).add c).add (PTS.const 1)
  exact PTS.cond' ((PTS.lt' lit.fst' n).and' (PTS.eq' bit lit.snd')) dst (PTS.const 0)

theorem pts_matrix : PTS M matrix := by
  have n : PTS M fun x : Formula => x.1 := PTS.fst
  have a := n.comp pts_letters
  have b := n.comp pts_bits
  have rows : PTS M fun x : Formula =>
      x.2.map fun t => row (letters x.1) (request x.1 (bits x.1) t) := by
    refine PTS.map₂ (F := fun (x : Formula) t => row (letters x.1) (request x.1 (bits x.1) t)) PTS.snd ?_
    refine PTS.map₂ (F := fun (p : Formula × Clause) v => request p.1.1 (bits p.1.1) p.2 v)
      (PTS.range' ((pts_up a).add (PTS.const 1))) ?_
    exact pts_request (pts_up (pts_up n)) (pts_up (pts_up b)) PTS.fst.snd' PTS.snd
  exact (pts_copies (n.comp pts_groups) a).append' rows

theorem matrix_size : PolyIn (fun x => (matrix x).length) csize :=
  (pts_matrix (M := treeModel)).2.mono fun x => length_le_csize _

end HasseJump.Thin.SAT
