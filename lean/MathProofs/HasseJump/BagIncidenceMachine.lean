import MathProofs.HasseJump.BagIncidenceIndex
import MathProofs.HasseJump.BagAtomScan

/-! # From the order to a numbered height-two question

All machine inputs are coded. The same entry routine also applies to
a relation specified by an arbitrary polynomial bit test.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded
open HasseTreedepth Param

variable {M : CostModel} {A : Type} [Code A] {R : A → ℕ → ℕ → Bool} {N : A → ℕ}

theorem pts_lower (r : PTS M fun q : A × ℕ × ℕ => R q.1 q.2.1 q.2.2) (size : PTS M N) :
    PTS M fun a => lower (R a) (N a) := by
  have n : PTS M fun q : A × ℕ × ℕ => N q.1 := PTS.fst.comp size
  have x : PTS M fun q : A × ℕ × ℕ => q.2.1 := PTS.snd.fst'
  have y : PTS M fun q : A × ℕ × ℕ => q.2.2 := PTS.snd.snd'
  have i := (y.sub n).div n
  have j := (y.sub n).mod n
  have edge := (PTS.fst.pair (i.pair j)).comp r
  have readBit : PTS M fun q : A × ℕ × ℕ => cell (R q.1) (N q.1) q.2.1 q.2.2 :=
    ((PTS.lt' x n).and' (PTS.le' n y)).and'
      ((PTS.eq' x i).or' (edge.and' (PTS.eq' x j)))
  have rows := PTS.matrixOf
    (rel := fun q : A × ℕ × ℕ => cell (R q.1) (N q.1) q.2.1 q.2.2)
    (PTS.range' (size.add (size.mul size))) readBit.1
  refine rows.recode fun a => ?_
  change enc ((code (R a) (N a)).N,rowsOf (code (R a) (N a)).lt) =
    enc (Param.matrixOf (List.range (N a + N a * N a)) (cell (R a) (N a)))
  rw [rowsOf_eq_range (code (R a) (N a)).lt (cell (R a) (N a)) (fun _ _ => rfl),
    Param.matrixOf,List.length_range] <;> rfl

def target (P : Poset) := lower (Pairs.edge P) P.code.N

theorem pts_target : PTS M target :=
  pts_lower (R := Pairs.edge) (N := fun P : Poset => P.code.N)
    (Pairs.pts_edge PTS.fst PTS.snd.fst' PTS.snd.snd') (pts_posetCode.comp pts_N)

theorem target_iff (P : Poset) {k : ℕ} (room : 2 ≤ k) :
    TreewidthLE (HasseAdj (target P).val.code.rel) k ↔ treewidth (HasseAdj P.code.rel) ≤ k := by
  have eq : relation (Pairs.edge P) P.code.N = HasseAdj P.code.rel :=
    funext fun x => funext fun y => propext (Pairs.edge_iff P x y)
  rw [target,lower_iff _ _ room,eq,BagTree.treewidth_le_iff,BagTree.shortBit_iff]

/-- The local branch stops at the sentinel two if both small widths fail. -/
theorem pts_local : PTS M fun P : Poset => Atoms.least P 1 := by
  have b : PTS M fun P : Poset => Atoms.largest P 1 + 2 :=
    (Atoms.pts_largest PTS.ident (PTS.const 1)).add (PTS.const 2)
  exact Atoms.pts_least PTS.ident (PTS.const 1) ((b.pow 2).2.mono fun P => by
    rw [csize_nat]
    exact Nat.le_succ _)

def ticks (P : Poset) : ℕ := bif decide (Atoms.least P 1 ≤ 1) then 0 else P.code.N

theorem pts_ticks : PTS M ticks :=
  PTS.cond' (PTS.le' pts_local (PTS.const 1)) (PTS.const 0) (pts_posetCode.comp pts_N)

end HasseJump.Frontier.Exact.Incidence.Coded
