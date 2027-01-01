import MathProofs.HasseJump.BagTableSize
import MathProofs.HasseJump.BagRegionCost

/-! # Polynomial operations on a supplied list of keys and a table

Both children range independently over the previous table. In particular
the cost here allows the entire list of candidates to be materialized.
-/

namespace HasseJump.Frontier.Exact
open HasseTreedepth Param BagTree Transfer.Traversal

variable {M : CostModel} {A : Type} [Code A]

abbrev CellInput := Poset × ℕ × Pattern ℕ × Tape

theorem pts_cellBit : PTS M fun x : CellInput => cellBit x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have n : PTS M fun x : CellInput => x.1.code.N := (PTS.fst.comp pts_posetCode).comp pts_N
  have a : PTS M fun x : CellInput => x.2.2.1 := PTS.snd.snd'.fst'
  have w : PTS M fun x : CellInput => x.2.2.2 := PTS.snd.snd'.snd'
  have len := PTS.eq' (PTS.length' w) (((PTS.const 2).mul (PTS.length' a.fst')).add (PTS.const 1))
  have cap := PTS.le' (PTS.length' w) (((PTS.const 2).mul n).add (PTS.const 1))
  have wid := PTS.le' (w.comp pts_bagWidth) PTS.snd.fst'
  have last := PTS.getD' (pts_reverse w) (PTS.const 0) (true,[])
  have test := (PTS.fst.pair ((PTS.append' a.fst' a.snd').pair w)).comp pts_regionBit
  exact ((len.and' cap).and' (wid.and' (pts_eqN last.snd' a.snd'))).and' test

theorem pts_pool : PTS M fun x : List ℕ × Bank => pool x.1 x.2 := by
  have live : PTS M fun x : List ℕ × Bank => x.2.filter fun w => decide (0 < w.length) :=
    PTS.filter₂ (P := fun _ (w : Tape) => decide (0 < w.length)) PTS.snd
      (PTS.lt' (PTS.const 0) (PTS.length' PTS.snd))
  have last (b : Bool) : PTS M fun x : List ℕ × Bank => [(b,x.1)] :=
    PTS.cons' ((PTS.const b).pair PTS.fst) (PTS.const [])
  have rights : PTS M fun x : (List ℕ × Bank) × Tape =>
      (x.1.2.filter fun w => decide (0 < w.length)).map fun r =>
        x.2 ++ r ++ [(false,x.1.1)] :=
    PTS.map₂ (F := fun (x : (List ℕ × Bank) × Tape) (r : Tape) => x.2 ++ r ++ [(false,x.1.1)]) (pts_up live)
      (PTS.append' (PTS.append' PTS.fst.snd' PTS.snd) (pts_up (pts_up (last false))))
  exact PTS.cons' (last true)
    (PTS.flatMap₂ (F := fun (x : List ℕ × Bank) (l : Tape) => (x.2.filter fun w => decide (0 < w.length)).map
      fun r => l ++ r ++ [(false,x.1)]) live rights)

theorem pts_pick {d : A → Bank} {p : A → Tape → Bool}
    (l : PTS M d) (test : PTS M fun q : A × Tape => p q.1 q.2) :
    PTS M fun x => pick (p x) (d x) :=
  (Residual.pts_first (P := p) l test []).snd'

abbrev RoundInput := Poset × ℕ × List (Pattern ℕ) × Bank

theorem pts_nextBank : PTS M fun x : RoundInput => nextBank x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have choices : PTS M fun q : RoundInput × Pattern ℕ => pool q.2.2 q.1.2.2.2 :=
    (PTS.snd.snd'.pair PTS.fst.snd'.snd'.snd').comp pts_pool
  have test : PTS M fun q : (RoundInput × Pattern ℕ) × Tape =>
      cellBit q.1.1.1 q.1.1.2.1 q.1.2 q.2 :=
    (PTS.fst.fst'.fst'.pair (PTS.fst.fst'.snd'.fst'.pair (PTS.fst.snd'.pair PTS.snd))).comp
      pts_cellBit
  exact PTS.map₂ (F := fun (x : RoundInput) (a : Pattern ℕ) => pick (cellBit x.1 x.2.1 a) (pool a.2 x.2.2.2))
    PTS.snd.snd'.fst' (pts_pick (p := fun q : RoundInput × Pattern ℕ => cellBit q.1.1 q.1.2.1 q.2) choices test)

end HasseJump.Frontier.Exact
