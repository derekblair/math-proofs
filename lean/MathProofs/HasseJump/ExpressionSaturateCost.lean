import MathProofs.HasseJump.ExpressionSaturateRun

/-! # Polynomial time for one round on numerical lists -/

namespace HasseJump.Clique.Search.Saturated.Numeric
open HasseTreedepth Param Coded Slots.Syntax

variable {A : Type} [Code A] {M : CostModel} {P : A → PosetCode}
  {K : A → ℕ} {R : A → Digits} {U : A → ℕ × ℕ}

private theorem pts_permits (d : Bool) {X Y : A → ℕ}
    (p : PTS M P) (r : PTS M R) (u : PTS M U) (x : PTS M X) (y : PTS M Y) :
    PTS M fun a => permits d (P a) (R a) (U a) (X a) (Y a) := by
  have row : PTS M fun a => ((R a,[]) : Row) := r.pair (PTS.const [])
  have left := PTS.eq' ((row.pair x).comp pts_shade) (u.fst'.add (PTS.const 1))
  have right := PTS.eq' ((row.pair y).comp pts_shade) (u.snd'.add (PTS.const 1))
  have g := p.comp pts_coverRows
  have arc := (pts_entry g x y).or' ((PTS.const (!d)).and' (pts_entry g y x))
  exact left.not'.or' (right.not'.or' arc)

theorem pts_allowed (d : Bool) (p : PTS M P) (r : PTS M R) (u : PTS M U) :
    PTS M fun a => allowed d (P a) (R a) (U a) := by
  have xs := PTS.range' (p.comp pts_N)
  have inner : PTS M fun q : (A × ℕ) × ℕ =>
      permits d (P q.1.1) (R q.1.1) (U q.1.1) q.1.2 q.2 :=
    pts_permits d (pts_up (pts_up p)) (pts_up (pts_up r)) (pts_up (pts_up u))
      PTS.fst.snd' PTS.snd
  exact (PTS.eq' u.fst' u.snd').not'.and' (pts_allB xs (pts_allB (pts_up xs) inner))

theorem pts_block (d : Bool) (p : PTS M P) (k : PTS M K) (r : PTS M R) :
    PTS M fun a => block d (P a) (K a) (R a) := by
  have ps := PTS.product' (PTS.range' k) (PTS.range' k)
  have kept := PTS.filter₂ (P := fun a => allowed d (P a) (R a)) ps
    (pts_allowed d (pts_up p) (pts_up r) PTS.snd)
  exact Frontier.pts_reverse (PTS.map₂ (F := fun _ v => (4,v)) kept
    ((PTS.const 4).pair PTS.snd))

theorem pts_accept (d : Bool) {W : A → Tape}
    (p : PTS M P) (k : PTS M K) (r : PTS M R) (w : PTS M W) :
    PTS M fun a => accept d (P a) (K a) (R a) (W a) := by
  have n := p.comp pts_N
  have len := PTS.le' (PTS.length' w) ((pts_horizon n).mul ((PTS.const 1).add (k.mul k)))
  have row : PTS M fun a => ((R a,[]) : Row) := r.pair (PTS.const [])
  have s := (w.comp Coded.pts_read).fst'
  have cmp : PTS M fun q : A × ℕ =>
      decide (colour (Coded.read (W q.1)).1 q.2 = shade (R q.1,[]) q.2) :=
    PTS.eq' (((pts_up s).pair PTS.snd).comp pts_colour) (((pts_up row).pair PTS.snd).comp pts_shade)
  exact len.and' ((pts_allB (PTS.range' n) cmp).and' (pts_matchesGraph d p (PTS.const ([],[])) w))

theorem pts_keep (d : Bool) {B : A → List Tape}
    (p : PTS M P) (k : PTS M K) (ps : PTS M B) (r : PTS M R) :
    PTS M fun a => keep d (P a) (K a) (B a) (R a) := by
  have extra := pts_block d p k r
  have full := PTS.map₂ (F := fun a w => w ++ block d (P a) (K a) (R a)) ps
    (PTS.append' PTS.snd (pts_up extra))
  exact (PTS.filter₂ (P := fun a => accept d (P a) (K a) (R a)) full
    (pts_accept d (pts_up p) (pts_up k) (pts_up r) PTS.snd)).comp pts_pick

theorem pts_step (d : Bool) :
    PTS M fun q : PosetCode × ℕ × List Digits × List Tape =>
      stepList d q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  let Q := PosetCode × ℕ × List Digits × List Tape
  have p : PTS M fun q : Q => q.1 := PTS.fst
  have k : PTS M fun q : Q => q.2.1 := PTS.snd.fst'
  have ps : PTS M fun q : Q => candidates q.1.N q.2.1 q.2.2.2 :=
    ((p.comp pts_N).pair (k.pair PTS.snd.snd'.snd')).comp pts_candidates
  exact PTS.flatMap₂ (F := fun q : Q => keep d q.1 q.2.1 (candidates q.1.N q.2.1 q.2.2.2))
    PTS.snd.snd'.fst' (pts_keep d (pts_up p) (pts_up k) (pts_up ps) PTS.snd)

end HasseJump.Clique.Search.Saturated.Numeric
