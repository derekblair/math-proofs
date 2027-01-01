import MathProofs.HasseJump.SlotWeights

/-! # Cost of the endpoint weights on unary dimensions and binary values -/
namespace HasseJump.Clique.Slots.Packed
open Binary (Word)
open CountWord HasseTreedepth Param

variable {M : CostModel} {A : Type} [Code A] {K R D I : A → ℕ}

theorem pts_baseWord (k : PTS M K) (m : PTS M R) :
    PTS M fun a => baseWord (K a) (R a) :=
  pts_product (F := fun _ _ => [false,true]) k m (PTS.const [false,true])

private theorem pts_nodeWord (k : PTS M K) (m : PTS M R) (i : PTS M I) :
    PTS M fun a => nodeWord (K a) (R a) (I a) :=
  pts_plus k (PTS.const [true])
    (pts_total (F := fun a _ => baseWord (K a) (R a)) k i (pts_up (pts_baseWord k m)))

private theorem pts_skipProduct {F : A → ℕ → Word} (k : PTS M K) (d : PTS M D) (i : PTS M I)
    (f : PTS M fun q : A × ℕ => F q.1 q.2) :
    PTS M fun a => skipProduct (K a) (D a) (I a) (F a) :=
  pts_product (F := fun a j => bif decide (j = I a) then [true] else F a j)
    k (d.add (PTS.const 1)) (PTS.cond' (PTS.eq' PTS.snd (pts_up i)) (PTS.const [true]) f)

private theorem pts_difference (k : PTS M K) (m : PTS M R) (d : PTS M D) (i : PTS M I) :
    PTS M fun a => difference (K a) (R a) (D a) (I a) := by
  unfold difference
  refine pts_skipProduct k d i ?_
  exact pts_plus (pts_up k) (pts_up (pts_nodeWord k m i))
    (pts_times (pts_up k) (pts_up (pts_minusOne k)) (pts_nodeWord (pts_up k) (pts_up m) PTS.snd))

private theorem pts_squareWord (k : PTS M K) (m : PTS M R) (d : PTS M D) (i : PTS M I) :
    PTS M fun a => squareWord (K a) (R a) (D a) (I a) :=
  pts_times k (pts_difference k m d i) (pts_difference k m d i)

theorem pts_divisor (k : PTS M K) (m : PTS M R) (d : PTS M D) :
    PTS M fun a => divisor (K a) (R a) (D a) :=
  pts_product (F := fun a => squareWord (K a) (R a) (D a)) k (d.add (PTS.const 1))
    (pts_squareWord (pts_up k) (pts_up m) (pts_up d) PTS.snd)

private theorem pts_endpointWord (k : PTS M K) (m : PTS M R) (d : PTS M D) (i : PTS M I)
    (top : Bool) : PTS M fun a => endpointWord (K a) (R a) (D a) (I a) top := by
  unfold endpointWord
  refine PTS.cond' (PTS.const top) (PTS.const [true]) ?_
  refine pts_skipProduct k d i ?_
  exact pts_times (pts_up k) (pts_up (pts_minusOne k)) (pts_nodeWord (pts_up k) (pts_up m) PTS.snd)

theorem pts_weightWord (k : PTS M K) (m : PTS M R) (d : PTS M D) (i : PTS M I)
    (top : Bool) : PTS M fun a => weightWord (K a) (R a) (D a) (I a) top :=
  pts_times k (pts_times k (pts_difference k m d i)
    (pts_skipProduct (F := fun a => squareWord (K a) (R a) (D a)) k d i
      (pts_squareWord (pts_up k) (pts_up m) (pts_up d) PTS.snd)))
    (pts_endpointWord k m d i top)

end HasseJump.Clique.Slots.Packed
