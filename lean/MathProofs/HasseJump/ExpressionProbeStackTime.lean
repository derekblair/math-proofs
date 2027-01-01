import MathProofs.HasseJump.ExpressionProbeStack
import MathProofs.HasseJump.ExpressionProbeBatchTime
import MathProofs.HasseJump.StackStep

/-! # Cost of one numerical stack transition

The top job determines the exponent. The order, pending stack and
output prefix enter through the size of the input code. We charge the
batch even on an empty stack or a leaf.
-/

namespace HasseJump.Clique.Search.Probe.Numeric
open HasseTreedepth Param Slots.Syntax
open Frontier.Transfer.Traversal (pts_tail)

variable {M : CostModel} {A : Type} [Code A] {N : A → ℕ}
  {S T : A → List ℕ} {Z : A → Stack} {X : A → Raw}

private theorem pts_merge (n : PTS M N) (s : PTS M S) (t : PTS M T) :
    PTS M fun i => merge (N i) (S i) (T i) :=
  Frontier.pts_listing (PTS.range' n) (PTS.append' s t)

private theorem pts_dropOne (n : PTS M N) (s : PTS M S) (t : PTS M T) :
    PTS M fun i => dropOne (N i) (S i) (T i) := by
  have v := PTS.cons' (PTS.getD' s (PTS.const 0) 0) (PTS.const [])
  exact (v.pair (PTS.const ([] : List ℕ))).pair ((pts_takeOut s v).pair (pts_merge n v t))

private theorem pts_children (n : PTS M N) (s : PTS M S) (t : PTS M T) (x : PTS M X) :
    PTS M fun i => children (N i) (S i) (T i) (X i) := by
  have l := pts_takeIn s x.fst'
  have r := pts_takeOut s x.fst'
  have u := pts_merge n (pts_takeIn t x.fst') x.snd'.fst'
  have w := pts_merge n (pts_takeOut t x.fst') x.snd'.snd'
  exact PTS.ite ((PTS.const 2).le (PTS.length' t))
    (PTS.ite ((PTS.length' l).beq (PTS.const 0)) (pts_dropOne n s w)
      (PTS.ite ((PTS.length' r).beq (PTS.const 0)) (pts_dropOne n s u)
        ((l.pair u).pair (r.pair w))))
    (pts_dropOne n s t)

private theorem pts_top (z : PTS M Z) : PTS M fun i => top (Z i) :=
  PTS.getD' z.fst' (PTS.const 0) (([],[]) : Job)

private theorem pts_advance (n : PTS M N) (z : PTS M Z) (x : PTS M X) :
    PTS M fun i => advance (N i) (Z i) (X i) := by
  have j := pts_top z
  have rest := pts_tail z.fst' (([],[]) : Job)
  have kids := pts_children n j.fst' j.snd' x
  have pending := PTS.cons' kids.fst' (PTS.cons' kids.snd' rest)
  exact PTS.ite ((PTS.length' z.fst').beq (PTS.const 0)) z
    (PTS.ite ((PTS.length' j.fst').le (PTS.const 1))
      (rest.pair (PTS.append' z.snd' j.fst')) (pending.pair z.snd'))

def bill (q : Poset × Stack) := 2^(top q.2).2.length + csize q

theorem tick_time {f : Service} (cost : PTS M f) :
    Within M bill (fun q : Poset × Stack => tick f q.1 q.2) := by
  have start : Within M bill (fun q => q) :=
    Within.of_pts PTS.ident (fun _ => Nat.le_add_left _ _)
  have ask : PTS M fun q : Poset × Stack => (q.1,(top q.2).2) :=
    PTS.fst.pair (pts_top PTS.snd).snd'
  have prepared := start.post ask
  have extra : PolyIn (fun q : Poset × Stack => 2^(top q.2).2.length) bill :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have cut := prepared.comp (chooseCut_time cost) (extra.add prepared.2)
  have finish : PTS M fun q : (Poset × Stack) × Raw => advance q.1.1.code.N q.1.2 q.2 :=
    pts_advance ((PTS.fst.fst'.comp pts_posetCode).comp pts_N) PTS.fst.snd' PTS.snd
  exact (start.pair cut).post finish

theorem pts_seed : PTS M seed := by
  have n : PTS M fun p : Poset => p.code.N := pts_posetCode.comp pts_N
  have j := (PTS.range' n).pair (PTS.const ([] : List ℕ))
  exact (PTS.cons' j (PTS.const [])).pair (PTS.const ([] : List ℕ))

theorem pts_ticks : PTS M ticks := by
  have n : PTS M fun p : Poset => p.code.N := pts_posetCode.comp pts_N
  exact ((PTS.const 2).mul n).add (PTS.const 1)

end HasseJump.Clique.Search.Probe.Numeric
