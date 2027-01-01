import MathProofs.HasseJump.SlotSyntaxGrid

/-! # Polynomial generation of the entire grid of directed expressions -/
namespace HasseJump.Clique.Slots.Syntax
open HasseTreedepth Param
open Binary (Word)

variable {M : CostModel} {A : Type} [Code A]
  {K I X R S N : A → ℕ} {W : A → Word} {D : A → Bool}

private theorem one {B : Type} [Code B] {F : A → B} (h : PTS M F) :
    PTS M fun x => [F x] := PTS.cons' h (PTS.const [])

theorem pts_copiesCode (k : PTS M K) (i : PTS M I) (d : PTS M D) (n : PTS M N) :
    PTS M fun x => copiesCode (K x) (I x) (D x) (N x) := by
  have lk := PTS.cond' d ((PTS.const 4).pair (i.pair k)) ((PTS.const 4).pair (k.pair i))
  have block : PTS M fun x => suffix (K x) (I x) (D x) :=
    PTS.cons' ((PTS.const 1).pair (k.pair (PTS.const 0))) (PTS.cons' (PTS.const (2,0,0))
      (PTS.cons' lk (one ((PTS.const 3).pair (k.pair (k.add (PTS.const 1)))))))
  exact PTS.flatMap₂ (F := fun x _ => suffix (K x) (I x) (D x)) (PTS.range' n) (pts_up block)

theorem pts_amount (w : PTS M W) (a : PTS M R) (b : PTS M S) (x : PTS M X) (d : PTS M D) :
    PTS M fun q => amount (W q) (R q) (S q) (X q) (D q) := by
  have test := fun c : Bool => (w.pair (x.pair (d.pair (PTS.const c)))).comp pts_hit
  exact (PTS.cond' (test false) a (PTS.const 0)).add (PTS.cond' (test true) b (PTS.const 0))

theorem pts_replace {O : A → OpCode} (k : PTS M K) (w : PTS M W) (a : PTS M R)
    (b : PTS M S) (op : PTS M O) :
    PTS M fun q => replace (K q) (W q) (R q) (S q) (O q) := by
  have i := op.snd'.fst'
  have node := one ((PTS.const 1).pair (i.pair (PTS.const 0)))
  have group := fun d : Bool => pts_copiesCode k i (PTS.const d)
    (pts_amount w a b op.snd'.snd' (PTS.const d))
  exact PTS.cond' (PTS.eq' op.fst' (PTS.const 1))
    (PTS.append' (PTS.append' node (group true)) (group false)) (one op)

theorem pts_expand {T : A → Tape} (k : PTS M K) (w : PTS M W) (a : PTS M R)
    (b : PTS M S) (t : PTS M T) :
    PTS M fun q => expand (K q) (W q) (R q) (S q) (T q) :=
  PTS.flatMap₂ (F := fun q => replace (K q) (W q) (R q) (S q)) t
    (pts_replace (pts_up k) (pts_up w) (pts_up a) (pts_up b) PTS.snd)

theorem pts_axis (b : Bool) :
    PTS M fun q : Input => dimension q.1.2.1 q.2 b :=
  (PTS.fst.snd'.fst'.pair (PTS.snd.pair (PTS.const b))).comp pts_dimension

theorem pts_requests : PTS M requests := by
  have k : PTS M fun q : Input => q.1.1 := PTS.fst.fst'
  have u := PTS.range' ((pts_axis (M := M) false).add (PTS.const 1))
  have v := PTS.range' ((pts_axis (M := M) true).add (PTS.const 1))
  unfold requests
  refine (k.add (PTS.const 2)).pair (PTS.map₂ u ?_)
  refine PTS.map₂ (F := fun (q : Input × ℕ) b => expand q.1.1.1 q.1.2 q.2 b q.1.1.2.2) (pts_up v) ?_
  exact pts_expand PTS.fst.fst'.fst'.fst' PTS.fst.fst'.snd' PTS.fst.snd'
    PTS.snd PTS.fst.fst'.fst'.snd'.snd'

end HasseJump.Clique.Slots.Syntax
