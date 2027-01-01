import MathProofs.HasseJump.SignedKernelOrder
import MathProofs.HasseJump.CountTipCost

/-! # Cost of finding the endpoints and interval witnesses

The scans operate on numerical indices. Even the intermediate lists
before removal of duplicate witnesses have polynomial code size.
-/

namespace HasseJump.Clique.Active
open HasseTreedepth Param CountProgram
open Targets (Source)

variable {M : CostModel} {A : Type} [Code A]

theorem pts_vertices : PTS M fun x : Source => List.range x.1.code.N :=
  PTS.range' ((PTS.fst.comp pts_posetCode).comp pts_N)

theorem pts_usable {X : A → Source} {I J : A → ℕ} (x : PTS M X) (i : PTS M I) (j : PTS M J) :
    PTS M fun a => usable (X a) (I a) (J a) :=
  (pts_entry ((x.fst'.comp pts_posetCode).comp pts_coverRows) i j).and'
    ((x.snd'.pair (i.pair j)).comp Targets.pts_nonneg)

theorem pts_incident : PTS M fun q : Source × ℕ => incident q.1 q.2 := by
  have x : PTS M fun z : (Source × ℕ) × ℕ => z.1.1 := PTS.fst.fst'
  have bit := (pts_usable x PTS.fst.snd' PTS.snd).or' (pts_usable x PTS.snd PTS.fst.snd')
  exact pts_anyB (F := fun z : (Source × ℕ) × ℕ =>
    usable z.1.1 z.1.2 z.2 || usable z.1.1 z.2 z.1.2) (pts_up pts_vertices) bit

theorem pts_endpoints : PTS M endpoints :=
  PTS.filter₂ (P := incident) pts_vertices pts_incident

theorem pts_amount : PTS M amount := PTS.length' pts_endpoints

theorem pts_choices : PTS M fun q : Source × ℕ × ℕ => choices q.1 q.2 := by
  have x : PTS M fun z : (Source × ℕ × ℕ) × ℕ => z.1.1 := PTS.fst.fst'
  have m := (x.fst'.comp pts_posetCode).comp pts_rowsOf
  have l := pts_entry m PTS.fst.snd'.fst' PTS.snd
  have r := pts_entry m PTS.snd PTS.fst.snd'.snd'
  have inactive := ((x.pair PTS.snd).comp pts_incident).not'
  exact PTS.filter₂ (P := fun q : Source × ℕ × ℕ => middle q.1 q.2)
    (pts_up pts_vertices) (inactive.and' (l.and' r))

theorem pts_takeFirst : PTS M takeFirst :=
  PTS.cond' (PTS.lt' (PTS.const 0) (PTS.length' PTS.ident))
    (PTS.cons' (PTS.getD' PTS.ident (PTS.const 0) 0) (PTS.const [])) (PTS.const [])

private theorem dedup_time : PTS M fun xs : List ℕ => xs.dedup := by
  let same := fun x y : ℕ => decide (x = y)
  refine (Distinct.pts_keep same (PTS.eq' PTS.fst PTS.snd)).of_eq fun xs => ?_
  have h := Distinct.decode same id (fun x y => by simp [same]) xs
  simpa only [List.map_id] using h.symm

theorem pts_retained : PTS M retained := by
  have pairs := PTS.product' (pts_endpoints (M := M)) pts_endpoints
  have chosen := PTS.flatMap₂ (F := fun x e => takeFirst (choices x e))
    pairs (pts_choices.comp pts_takeFirst)
  exact (PTS.append' pts_endpoints chosen).comp dedup_time

end HasseJump.Clique.Active
