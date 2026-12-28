import MathProofs.HasseJump.SignedIntervalWeights
import MathProofs.HasseJump.SignedKernelCost

/-! # Computing the comparison and weight changes on the full square -/

namespace HasseJump.Clique.Active.Interval
open HasseTreedepth Param CountProgram
open Targets (Source)

variable {M : CostModel}

private abbrev Cell := Source × ℕ × ℕ

theorem pts_keep : PTS M fun q : Cell => keep q.1 q.2.1 q.2.2 := by
  have x : PTS M fun q : Cell => q.1 := PTS.fst
  have i : PTS M fun q : Cell => q.2.1 := PTS.snd.fst'
  have j : PTS M fun q : Cell => q.2.2 := PTS.snd.snd'
  have a := (x.pair i).comp pts_incident
  have b := (x.pair j).comp pts_incident
  have l := x.comp pts_endpoints
  have rows := (x.fst'.comp pts_posetCode).comp pts_rowsOf
  have low := pts_anyB (F := fun q : Cell × ℕ => edge q.1.1 q.2 q.1.2.1) l
    (pts_entry (pts_up rows) PTS.snd (pts_up i))
  have high := pts_anyB (F := fun q : Cell × ℕ => edge q.1.1 q.1.2.2 q.2) l
    (pts_entry (pts_up rows) (pts_up j) PTS.snd)
  have middle := pts_anyB (F := fun q : Cell × ℕ =>
    edge q.1.1 q.1.2.1 q.2 && edge q.1.1 q.2 q.1.2.2) l
    ((pts_entry (pts_up rows) (pts_up i) PTS.snd).and'
      (pts_entry (pts_up rows) PTS.snd (pts_up j)))
  exact ((pts_entry rows i j).and' (a.or' low)).and' ((b.or' high).and' ((a.or' b).or' middle))

theorem pts_matrix {A : Type} [Code A] {f : Source → ℕ → ℕ → A}
    (h : PTS M fun q : Source × ℕ × ℕ => f q.1 q.2.1 q.2.2) :
    PTS M fun x => matrix x (f x) := by
  have cell : PTS M fun q : (Source × ℕ) × ℕ => f q.1.1 q.1.2 q.2 :=
    (PTS.fst.fst'.pair (PTS.fst.snd'.pair PTS.snd)).comp h
  exact PTS.map₂ (F := fun (x : Source) i => (List.range x.1.code.N).map (f x i))
    pts_vertices (PTS.map₂ (F := fun (q : Source × ℕ) j => f q.1 q.2 j)
      (pts_up pts_vertices) cell)

theorem pts_thin : PTS M thin := by
  have n : PTS M fun x : Source => x.1.code.N := (PTS.fst.comp pts_posetCode).comp pts_N
  have rows := pts_matrix (M := M) (f := keep) pts_keep
  refine (n.pair rows).recode fun x => ?_
  change enc (x.1.code.N,rowsOf (thin x).code.lt) = enc (x.1.code.N,matrix x (keep x))
  have e : rowsOf (thin x).code.lt = matrix x (keep x) :=
    rowsOf_eq_range _ (keep x) fun _ _ => rfl
  rw [e]

theorem pts_mask : PTS M mask := by
  have bit : PTS M fun q : Cell => entry (coverRows q.1.1.code) q.2.1 q.2.2 :=
    pts_entry ((PTS.fst.fst'.comp pts_posetCode).comp pts_coverRows) PTS.snd.fst' PTS.snd.snd'
  have s : PTS M fun q : Cell => entry q.1.2.1 q.2.1 q.2.2 :=
    pts_entry PTS.fst.snd'.fst' PTS.snd.fst' PTS.snd.snd'
  have m : PTS M fun q : Cell => Binary.weight q.1.2.2 q.2 :=
    PTS.getD' (PTS.getD' PTS.fst.snd'.snd' PTS.snd.fst' []) PTS.snd.snd' []
  have signs := pts_matrix (f := sign) (PTS.cond' bit s (PTS.const true))
  have words := pts_matrix (f := magnitude) (PTS.cond' bit m (PTS.const [true]))
  exact pts_thin.pair (signs.pair words)

end HasseJump.Clique.Active.Interval
