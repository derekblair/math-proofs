import MathProofs.HasseJump.ExpressionProbeTableBankTime

/-! # Polynomial time for one layer of exchange tickets

The oracle receives the original bank with one tag dropped. The new
ticket instead uses the bank stored at the source of the exchange.
Both scans and the copying of all candidate banks are charged here.
-/

namespace HasseJump.Clique.Search.Probe.Table
open HasseTreedepth Param

variable {M : CostModel} {f : Check} {A : Type} [Code A]
  {Q : A → Input} {P : A → Poset} {B : A → Bank} {S : A → Tickets} {X : A → ℕ}

theorem pts_start (q : PTS M Q) (b : PTS M B) :
    PTS M fun i => start (Q i) (B i) := by
  have used : PTS M fun z : A × Tag => (B z.1).any fun u => decide (u.1 = z.2.1) :=
    pts_anyB (F := fun z : (A × Tag) × Tag => decide (z.2.1 = z.1.2.1))
      (pts_up b) (PTS.eq' PTS.snd.fst' PTS.fst.snd'.fst')
  have vacant := PTS.filter₂ (P := fun i (t : Tag) =>
    !((B i).any fun u => decide (u.1 = t.1))) (pts_free q) used.not'
  exact PTS.map₂ (F := fun i t => (t,B i)) vacant (PTS.snd.pair (pts_up b))

theorem pts_exits (hf : PTS M f) (p : PTS M P) (b : PTS M B) (s : PTS M S) :
    PTS M fun i => exits f (P i) (B i) (S i) :=
  PTS.filter₂ (P := fun i (a : Tag × Bank) => !f (P i,B i,a.1)) s
    (((pts_up p).pair ((pts_up b).pair PTS.snd.fst')).comp hf).not'

private theorem pts_swaps (hf : PTS M f) (p : PTS M P) (b : PTS M B)
    (s : PTS M S) (x : PTS M X) :
    PTS M fun i => swaps f (P i) (B i) (S i) (X i) := by
  let Row := (Tag × Bank) × Tag
  have row : PTS M fun z : A × Row => z.2 := PTS.snd
  have owner := PTS.eq' row.snd'.fst' (pts_up x)
  have reduced := pts_drop (pts_up b) row.snd'
  have test := ((pts_up p).pair (reduced.pair row.fst'.fst')).comp hf
  have valid := PTS.filter₂ (P := fun i (a : Row) =>
    decide (a.2.1 = X i) && !f (P i,drop (B i) a.2,a.1.1))
    (PTS.product' s b) (owner.and' test.not')
  exact PTS.map₂ (F := fun _ (a : Row) => a.1.1 :: drop a.1.2 a.2) valid
    (PTS.cons' row.fst'.fst' (pts_drop row.fst'.snd' row.snd'))

private theorem pts_options (hf : PTS M f) (p : PTS M P) (b : PTS M B)
    (s : PTS M S) (x : PTS M X) :
    PTS M fun i => options f (P i) (B i) (S i) (X i) := by
  have old := PTS.filter₂ (P := fun i (a : Tag × Bank) => decide (a.1.1 = X i)) s
    (PTS.eq' PTS.snd.fst'.fst' (pts_up x))
  exact PTS.append' (PTS.map₂ (F := fun _ (a : Tag × Bank) => a.2) old PTS.snd.snd')
    (pts_swaps hf p b s x)

private theorem pts_grow (hf : PTS M f) (q : PTS M Q) (b : PTS M B) (s : PTS M S) :
    PTS M fun i => grow f (Q i) (B i) (S i) := by
  let choices := fun i => options f (Q i).1 (B i) (S i)
  have banks : PTS M fun z : A × Tag => choices z.1 z.2.1 :=
    pts_options hf (pts_up q.fst') (pts_up b) (pts_up s) PTS.snd.fst'
  have live := PTS.filter₂ (P := fun i (t : Tag) => !decide ((choices i t.1).length = 0))
    (pts_free q) (PTS.eq' (PTS.length' banks) (PTS.const 0)).not'
  have nextBank := pts_clip (pts_up (pts_orderSize q)) (PTS.getD' banks (PTS.const 0) [])
  exact PTS.map₂ (F := fun i (t : Tag) =>
    (t,clip (Q i).1.code.N ((choices i t.1).getD 0 []))) live (PTS.snd.pair nextBank)

theorem pts_tick (hf : PTS M f) (q : PTS M Q) (b : PTS M B) (s : PTS M S) :
    PTS M fun i => tick f (Q i) (B i) (S i) :=
  PTS.cond' (PTS.eq' (PTS.length' (pts_exits hf q.fst' b s)) (PTS.const 0))
    (pts_grow hf q b s) s

end HasseJump.Clique.Search.Probe.Table
