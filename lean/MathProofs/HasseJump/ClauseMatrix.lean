import MathProofs.HasseJump.ClauseGraph

/-! # Generating the matrix with the extra endpoint tests -/

namespace HasseJump.WeightedCNF
open HasseTreedepth Param

def edge (k n w : ℕ) (x y : NDesc) :=
  wAdjL k n w x y && (clean k n w x && clean k n w y)

def matrix (k n w : ℕ) (rs : Rows) := GraphCode.ofGraph (graph k n w rs)

theorem matrix_data (k n w : ℕ) (rs : Rows) :
    (matrix k n w rs).toData =
      matrixOf (ndescWL k n 1 1 1 w (singleGate rs)) (edge k n w) := by
  rw [matrix,GraphCode.toData_ofGraph_eq _ wnumD (edge k n w) ?_,map_wnumD_toList]
  intro u v
  rw [edge,wAdjL_numD,Bool.eq_iff_iff,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_iff,decide_eq_true_iff] <;> rfl

variable {M : CostModel}

abbrev Columns := ℕ × List ℕ × List ℕ × List ℕ × List ℕ

theorem pts_checkPad (w : ℕ) : PTS M fun q : Columns =>
    checkPad q.1 w q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  unfold checkPad
  apply PTS.allOf (PTS.const (List.range w))
  unfold padOK
  pts

abbrev Endpoint := (ℕ × ℕ) × NDesc

theorem pts_clean (w : ℕ) : PTS M fun q : Endpoint => clean q.1.1 q.1.2 w q.2 := by
  have k : PTS M fun q : Endpoint => q.1.1 := PTS.fst.fst'
  have b : PTS M fun q : Endpoint => q.1.2+1 := PTS.fst.snd'.add (PTS.const 1)
  have places := ((((PTS.const 2).mul k).add (PTS.const 1)).pair
    (PTS.snd.comp NDesc.c4')).comp (pts_digits w)
  have values := (b.pair (PTS.snd.comp NDesc.c5')).comp (pts_digits w)
  have lo := (b.pair (PTS.snd.comp NDesc.c6')).comp (pts_digits w)
  have hi := (b.pair (PTS.snd.comp NDesc.c7')).comp (pts_digits w)
  exact ((PTS.snd.comp NDesc.tag').eq' (PTS.const 2)).cond'
    ((k.pair (places.pair (values.pair (lo.pair hi)))).comp (pts_checkPad w)) (PTS.const true)

theorem pts_edge (w : ℕ) : PTS M fun q : (ℕ × ℕ) × NDesc × NDesc =>
    edge q.1.1 q.1.2 w q.2.1 q.2.2 :=
  (pts_wAdjL w).and' (((PTS.fst.pair PTS.snd.fst').comp (pts_clean w)).and'
    ((PTS.fst.pair PTS.snd.snd').comp (pts_clean w)))

theorem pts_singleGate : PTS M singleGate := by
  have gate : PTS M fun rs : Rows => Leaf.gate ⟨true,rs⟩ :=
    ((PTS.const true).pair ((PTS.const Lit.dflt).pair
      ((PTS.const true).pair PTS.ident))).recode fun _ => rfl
  exact (gate.cons' (PTS.const [])).cons' (PTS.const [])

def environment (x : Data) : WDescEnv := ((x.1,x.2.1),(1,1,1),singleGate x.2.2)

theorem pts_matrix (w : ℕ) : PTS M fun x : Data => matrix x.1 x.2.1 w x.2.2 := by
  have env : PTS M environment :=
    (PTS.fst.pair PTS.snd.fst').pair ((PTS.const (1,1,1)).pair (PTS.snd.snd'.comp pts_singleGate))
  have rel : PTS M fun q : Data × NDesc × NDesc =>
      edge q.1.1 q.1.2.1 w q.2.1 q.2.2 :=
    ((PTS.fst.fst'.pair PTS.fst.snd'.fst').pair PTS.snd).comp (pts_edge w)
  refine (PTS.matrixOf (env.comp (pts_ndescWL w)) rel.1).recode fun x => ?_
  exact congrArg enc (matrix_data x.1 x.2.1 w x.2.2)

def toClique {w : ℕ} (x : Input w) :=
  (matrix x.val.1 x.val.2.1 w x.val.2.2,wcsKW 1 x.val.1 w)

theorem pts_toClique (w : ℕ) : PTS M (toClique (w := w)) := by
  have data : PTS M fun x : Input w => x.val := PTS.ident.recode fun _ => rfl
  exact data.comp ((pts_matrix w).pair (((PTS.const 1).pair PTS.fst).comp (pts_wcsKW w)))

end HasseJump.WeightedCNF
