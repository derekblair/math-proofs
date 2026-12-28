import MathProofs.HasseJump.ExpressionJudge
import MathProofs.HasseJump.ExpressionRowsCost

/-! # Polynomial work for a numerical test, including rejected candidates -/

namespace HasseJump.Clique.Search.Coded
open HasseTreedepth Param Slots.Syntax

variable {M : CostModel} {A : Type} [Code A]
  {P : A → PosetCode} {R : A → Row} {W : A → Tape}

private theorem pts_both (d : Bool) {U V : A → Bool} (u : PTS M U) (v : PTS M V) :
    PTS M fun x => both d (U x) (V x) :=
  u.or' ((PTS.const (!d)).and' v)

private theorem pts_pair (d : Bool) {S : A → View} {X Y : A → ℕ} (p : PTS M P)
    (a : PTS M R) (s : PTS M S) (x : PTS M X) (y : PTS M Y) :
    PTS M fun z => pairOK d (P z) (R z) (S z) (X z) (Y z) := by
  have i := (s.fst'.pair x).comp pts_colour
  have j := (s.fst'.pair y).comp pts_colour
  have g := p.comp pts_coverRows
  have target := pts_both d (pts_entry g x y) (pts_entry g y x)
  have arcs := pts_both d (Shortcut.pts_edge s.snd' x y) (Shortcut.pts_edge s.snd' y x)
  have f := (a.pair ((i.sub (PTS.const 1)).pair (j.sub (PTS.const 1)))).comp pts_later
  have total := arcs.or' f
  exact (PTS.eq' i (PTS.const 0)).or' ((PTS.eq' j (PTS.const 0)).or'
    (PTS.cond' target total total.not'))

theorem pts_matchesGraph (d : Bool) (p : PTS M P) (a : PTS M R) (w : PTS M W) :
    PTS M fun z => matchesGraph d (P z) (R z) (W z) := by
  have xs := PTS.range' (p.comp pts_N)
  have inner : PTS M fun q : (A × ℕ) × ℕ =>
      pairOK d (P q.1.1) (R q.1.1) (read (W q.1.1)) q.1.2 q.2 :=
    pts_pair d (pts_up (pts_up p)) (pts_up (pts_up a))
      (pts_up (pts_up (w.comp pts_read))) PTS.fst.snd' PTS.snd
  exact (w.comp pts_clean).and' (pts_allB xs (pts_allB (pts_up xs) inner))

theorem pts_horizon {N : A → ℕ} (n : PTS M N) : PTS M fun x => horizon (N x) :=
  ((n.mul n).add ((PTS.const 3).mul n)).add (PTS.const 1)

theorem pts_judge (d : Bool) (p : PTS M P) (a : PTS M R) (w : PTS M W) :
    PTS M fun z => judge d (P z) (R z) (W z) := by
  have n := p.comp pts_N
  have len := PTS.le' (PTS.length' w) (pts_horizon n)
  have s := (w.comp pts_read).fst'
  have cmp : PTS M fun q : A × ℕ => decide (colour (read (W q.1)).1 q.2 = shade (R q.1) q.2) :=
    PTS.eq' (((pts_up s).pair PTS.snd).comp pts_colour) (((pts_up a).pair PTS.snd).comp pts_shade)
  exact len.and' ((pts_allB (PTS.range' n) cmp).and' (pts_matchesGraph d p a w))

theorem pts_finish (d : Bool) (p : PTS M P) (w : PTS M W) :
    PTS M fun z => finish d (P z) (W z) := by
  have s := (w.comp pts_read).fst'
  have hit : PTS M fun q : A × ℕ => !(decide (colour (read (W q.1)).1 q.2 = 0)) :=
    (PTS.eq' (((pts_up s).pair PTS.snd).comp pts_colour) (PTS.const 0)).not'
  exact (pts_allB (PTS.range' (p.comp pts_N)) hit).and'
    (pts_matchesGraph d p (PTS.const ([],[])) w)

end HasseJump.Clique.Search.Coded
