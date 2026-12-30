import MathProofs.HasseJump.DagFaceCost
import MathProofs.HasseJump.DagMoveCost

/-! # Polynomial block generation given the mask limit -/
namespace HasseJump.Clique.Slots.Syntax.Shortcut
open HasseTreedepth Param
open Orientation (Frame Stack pts_digit)
variable {A : Type} [Code A] {M : CostModel}
  {E : A → Config} {B : A → Bool} {L R : A → Frame} {I J : A → ℕ}

theorem pts_merge (e : PTS M E) (b : PTS M B) (l : PTS M L) (r : PTS M R) :
    PTS M fun a => merge (E a) (B a) (L a) (R a) := by
  have old := PTS.append' (pts_decorate e (PTS.const 1) l) (pts_decorate e (PTS.const 2) r)
  have spare := pts_decorate e (PTS.const 0) (PTS.append' l r)
  exact PTS.cons' (PTS.const (2,0,0)) (PTS.append' (pts_connect e.fst' old)
    (pts_reroute (e.fst'.comp pts_N) b old spare))

theorem pts_rename (e : PTS M E) (b : PTS M B) (i : PTS M I) (j : PTS M J) (r : PTS M R) :
    PTS M fun a => rename (E a) (B a) (I a) (J a) (R a) := by
  have changed := PTS.map₂ (F := fun a (v : ℕ × ℕ) =>
      (v.1,Term.recode (I a) (J a) v.2)) r
    (PTS.snd.fst'.pair (Orientation.pts_recode (pts_up i) (pts_up j) PTS.snd.snd'))
  exact pts_reroute (e.fst'.comp pts_N) b (pts_decorate e ((PTS.const 1).add (pts_digit b)) r)
    (pts_decorate e (PTS.const 0) changed)

theorem pts_emit : PTS M fun q : Config × Stack × Compiler.Node => emit q.1 q.2.1 q.2.2 := by
  have e : PTS M fun q : Config × Stack × Compiler.Node => q.1 := PTS.fst
  have fs : PTS M fun q : Config × Stack × Compiler.Node => q.2.1 := PTS.snd.fst'
  have a : PTS M fun q : Config × Stack × Compiler.Node => q.2.2 := PTS.snd.snd'
  have i := a.snd'.snd'.fst'
  have j := a.snd'.snd'.snd'
  have dest := (PTS.const 1).add (pts_digit a.fst')
  have empty := pts_name e (PTS.const []) dest ((PTS.const 0).pair i)
  have leaf := pts_name e (PTS.cons' (j.pair i) (PTS.const [])) dest (j.pair i)
  have l := PTS.getD' fs (PTS.const 1) []
  have r := PTS.getD' fs (PTS.const 0) []
  have test := fun m : ℕ => PTS.eq' a.snd'.fst' (PTS.const m)
  exact PTS.cond' (test 0)
    (PTS.cons' ((PTS.const 0).pair (empty.pair (PTS.const 0))) (PTS.const []))
    (PTS.cond' (test 1) (PTS.cons' ((PTS.const 1).pair (leaf.pair j)) (PTS.const []))
      (PTS.cond' (test 2) (pts_merge e a.fst' l r)
        (PTS.cond' (test 3) (pts_rename e a.fst' i j r) (PTS.const []))))

/-- The extra argument is generated once. All other data, including the
order and the bank marks, are reconstructed from the original tape. -/
def prepare (a : Source × ℕ) : Source :=
  let q := a.1
  let e := (matrix q,q.1,a.2)
  (3*q.1*a.2,q.2.1,((Compiler.annotate q.2.2).2.foldl (Orientation.writeBlock emit e)
    ([],[])).2)

theorem pts_prepare : PTS M prepare := by
  have q : PTS M fun a : Source × ℕ => a.1 := PTS.fst
  have pad : PTS M fun a : Source × ℕ => a.2 := PTS.snd
  have cfg := (q.comp pts_matrix).pair (q.fst'.pair pad)
  have tape := (q.snd'.snd'.comp Compiler.pts_annotate).snd'
  have scan := (cfg.pair tape).comp (Orientation.pts_blocks emit pts_emit)
  exact (((PTS.const 3).mul q.fst').mul pad).pair (q.snd'.fst'.pair scan.snd')

end HasseJump.Clique.Slots.Syntax.Shortcut
