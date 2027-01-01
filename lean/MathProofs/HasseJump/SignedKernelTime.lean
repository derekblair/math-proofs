import MathProofs.HasseJump.SignedKernelCost

/-! # Constructing the reduced order and both weight matrices -/

namespace HasseJump.Clique.Active
open HasseTreedepth Param CountProgram
open Targets (Source)

variable {M : CostModel}

theorem pts_grid {A : Type} [Code A] {f : Source → ℕ → ℕ → A}
    (h : PTS M fun q : Source × ℕ × ℕ => f q.1 q.2.1 q.2.2) :
    PTS M fun x => grid x (f x) := by
  have rows : PTS M fun z : (Source × ℕ) × ℕ => retained z.1.1 :=
    pts_up (pts_up pts_retained)
  have i := PTS.getD' rows PTS.fst.snd' 0
  have j := PTS.getD' rows PTS.snd 0
  have cell := (PTS.fst.fst'.pair (i.pair j)).comp h
  have xs := PTS.range' (PTS.length' (pts_retained (M := M)))
  exact PTS.map₂ (F := fun (x : Source) i =>
    (List.range (retained x).length).map fun j => f x (old x i) (old x j)) xs
    (PTS.map₂ (F := fun (q : Source × ℕ) j => f q.1 (old q.1 q.2) (old q.1 j))
      (pts_up xs) cell)

theorem pts_suborder : PTS M suborder := by
  have t : PTS M fun q : Source × ℕ × ℕ => entry (rowsOf q.1.1.code.lt) q.2.1 q.2.2 :=
    pts_entry ((PTS.fst.fst'.comp pts_posetCode).comp pts_rowsOf) PTS.snd.fst' PTS.snd.snd'
  have rows := pts_grid (f := fun x => entry (rowsOf x.1.code.lt)) t
  refine ((PTS.length' pts_retained).pair rows).recode fun x => ?_
  change enc ((retained x).length,rowsOf (suborder x).code.lt) =
    enc ((retained x).length,grid x (entry (rowsOf x.1.code.lt)))
  have e : rowsOf (suborder x).code.lt = grid x (entry (rowsOf x.1.code.lt)) :=
    rowsOf_eq_range _ (fun i j => entry (rowsOf x.1.code.lt) (old x i) (old x j))
      fun i j => (getD_rowsOf x.1.code.lt (original x i) (original x j)).symm
  rw [e]

theorem pts_reduce : PTS M reduce := by
  have bit : PTS M fun q : Source × ℕ × ℕ => entry (coverRows q.1.1.code) q.2.1 q.2.2 :=
    pts_entry ((PTS.fst.fst'.comp pts_posetCode).comp pts_coverRows) PTS.snd.fst' PTS.snd.snd'
  have s : PTS M fun q : Source × ℕ × ℕ => entry q.1.2.1 q.2.1 q.2.2 :=
    pts_entry PTS.fst.snd'.fst' PTS.snd.fst' PTS.snd.snd'
  have m : PTS M fun q : Source × ℕ × ℕ => Binary.weight q.1.2.2 q.2 :=
    PTS.getD' (PTS.getD' PTS.fst.snd'.snd' PTS.snd.fst' []) PTS.snd.snd' []
  have signs := pts_grid (f := sign) (PTS.cond' bit s (PTS.const true))
  have words := pts_grid (f := magnitude) (PTS.cond' bit m (PTS.const [true]))
  exact pts_suborder.pair (signs.pair words)

end HasseJump.Clique.Active
