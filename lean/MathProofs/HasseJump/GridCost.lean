import MathProofs.HasseJump.GridQuery
import MathProofs.HasseJump.ClauseReduction

/-! # Cost of forming the order, signs and magnitudes

The matrix of the source graph need not be symmetric. The two lookups
in gadjN implement exactly the graph attached to its code.
-/

namespace HasseJump.Clique.Grid
open HasseTreedepth Param

variable {M : CostModel}

private abbrev Data := ℕ × ℕ × List (List Bool)
private abbrev Position := (Data × ℕ) × ℕ

private theorem pts_square {A : Type} [Code A] {f : Data → ℕ → ℕ → A}
    (h : PTS M fun p : Position => f p.1.1 p.1.2 p.2) :
    PTS M fun q : Data => square (total q.2.1 q.1) (f q) := by
  have l : PTS M fun q : Data => List.range (total q.2.1 q.1) := by
    unfold total blocks
    pts
  exact PTS.map₂ (F := fun (q : Data) i => (List.range (total q.2.1 q.1)).map (f q i)) l
    (PTS.map₂ (F := fun (p : Data × ℕ) j => f p.1 p.2 j) (PTS.fst.comp l) h)

private theorem pts_next : PTS M fun p : ℕ × ℕ × ℕ => nextBit p.1 p.2.1 p.2.2 := by
  unfold nextBit stage coord
  pts

private theorem pts_wire : PTS M fun p : Position => wireBit p.1.1.2.1 p.1.1.1 p.1.2 p.2 := by
  have k : PTS M fun p : Position => p.1.1.2.1 := by pts
  have a : PTS M fun p : Position => bank p.1.1.1 p.1.2 := by unfold bank; pts
  have b : PTS M fun p : Position => bank p.1.1.1 p.2 := by unfold bank; pts
  have sides : PTS M fun p : Position => !upper p.1.2 && upper p.2 := by unfold upper; pts
  have diff : PTS M fun p : Position => !decide (digit p.1.1.1 p.1.2 = digit p.1.1.1 p.2) := by
    unfold digit
    pts
  exact sides.and' (((a.eq' b).or' ((k.pair (a.pair b)).comp pts_next)).or'
    (((k.pair (b.pair a)).comp pts_next).and' diff))

private theorem pts_earns (pad : Bool) :
    PTS M fun p : Position => earns pad p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2 := by
  have testBit : PTS M fun t : Data × ℕ × ℕ × ℕ × ℕ =>
      gate pad t.1.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
    unfold gate gadjN entryN
    pts
  have loc (d : Bool) : PTS M fun p : Position => coord p.1.1.2.1 (bank p.1.1.1 p.1.2) d := by
    unfold coord bank
    pts
  have args : PTS M fun p : Position => (digit p.1.1.1 p.1.2,digit p.1.1.1 p.2) := by
    unfold digit
    pts
  have base : PTS M fun p : Position => !upper p.1.2 && upper p.2 &&
      decide (bank p.1.1.1 p.1.2 = bank p.1.1.1 p.2) := by
    unfold upper bank
    pts
  exact base.and' ((PTS.fst.fst'.pair ((loc false).pair ((loc true).pair args))).comp testBit)

private def raw (q : GraphCode × ℕ) : Data := (q.1.m,q.2,rowsOf q.1.adj)

private theorem pts_raw : PTS M raw := by
  have g : PTS M fun q : GraphCode × ℕ => q.1.toData := PTS.fst.comp GraphCode.toData'
  exact g.fst'.pair (PTS.snd.pair g.snd')

theorem pts_order : PTS M fun q : GraphCode × ℕ => order q.2 q.1.m := by
  have size : PTS M fun d : Data => total d.2.1 d.1 := by unfold total blocks; pts
  have matrix := pts_square (M := M) (f := fun d => wireBit d.2.1 d.1) pts_wire
  refine (pts_raw.comp (size.pair matrix)).recode fun q => ?_
  change enc (total q.2 q.1.m,rowsOf (order q.2 q.1.m).code.lt) =
    enc (total q.2 q.1.m,square (total q.2 q.1.m) (wireBit q.2 q.1.m))
  rw [rowsOf_eq_range (order q.2 q.1.m).code.lt (wireBit q.2 q.1.m) (fun _ _ => rfl)]
  rfl

theorem pts_query (pad neg : Bool) : PTS M (query pad neg) := by
  let f := fun d : Data => earns pad d.1 d.2.1 d.2.2
  have testBit := pts_earns (M := M) pad
  have s := pts_square (f := fun d i j => neg && !(f d i j))
    ((PTS.const neg).and' testBit.not')
  have m := pts_square (f := fun d i j => bif neg || f d i j then [true] else [])
    (PTS.cond' ((PTS.const neg).or' testBit) (PTS.const [true]) (PTS.const []))
  exact pts_order.pair (pts_raw.comp (s.pair m))

end HasseJump.Clique.Grid
