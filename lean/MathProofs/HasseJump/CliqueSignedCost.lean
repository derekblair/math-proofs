import MathProofs.HasseJump.CliqueSignedRead
import MathProofs.HasseJump.CliqueBagSide

/-! # Signed batches in terms of clique-width and biclique side

The expression and the two parameters occur only in the analysis.
The order matrix and the signed binary weights enter once.
-/

namespace HasseJump.Clique.Biclique
open HasseTreedepth Param CountProgram
open Binary (Word)
open Targets (extent Source)

variable {M : CostModel}

theorem pts_area : PTS M area := by
  have n : PTS M fun q : Packet => q.1.N := PTS.fst.comp pts_N
  exact n.mul n

theorem pts_ask : PTS M fun x : Packet × Word => ask x.1 x.2 :=
  PTS.cond' (PTS.le' (PTS.length' PTS.snd) (PTS.fst.comp pts_area))
    ((PTS.fst.snd'.pair PTS.snd).comp Guarded.pts_count) (PTS.const [])

theorem pts_rank : PTS M fun x : Packet × Word => rank x.1 x.2 := by
  have t : PTS M fun x : Packet × Word => x.1.2 := PTS.fst.snd'
  have test : PTS M fun x : Packet × Word => decide (x.2.length = area x.1) :=
    PTS.eq' (PTS.length' PTS.snd) (PTS.fst.comp pts_area)
  have n := (t.pair PTS.snd).comp Guarded.pts_count
  have zero := ((n.pair (PTS.const ([] : Word))).comp Binary.pts_scan).snd'.snd'
  have r := (t.pair ((PTS.const false).pair PTS.snd)).comp Guarded.pts_index
  exact PTS.cond' (test.and' zero.not') ((PTS.const true).pair r.snd') (PTS.const (false,[]))

theorem pts_seek : PTS M fun x : Packet × Word => seek x.1 x.2 := by
  have t : PTS M fun x : Packet × Word => x.1.2 := PTS.fst.snd'
  have n := (t.pair (PTS.const ([] : Word))).comp Guarded.pts_count
  have bad := ((n.pair PTS.snd).comp Binary.pts_scan).snd'.snd'
  have z := ((t.pair ((PTS.const true).pair PTS.snd)).comp Guarded.pts_index).fst'
  have u := (PTS.fst.fst'.pair z).comp Refinement.pts_finish
  exact PTS.cond' bad.not' ((PTS.const true).pair (z.pair u)) (PTS.const (false,[],[]))

theorem pts_reply : PTS M fun x : Packet × Batch => reply x.1 x.2 :=
  ((PTS.fst.pair PTS.snd.fst').comp (PTS.map pts_ask)).pair
    (((PTS.fst.pair PTS.snd.snd'.fst').comp (PTS.map pts_rank)).pair
      ((PTS.fst.pair PTS.snd.snd'.snd').comp (PTS.map pts_seek)))

def measure (x : Source × Batch) := extent x.1 + csize x.2

theorem run_time (M : CostModel) :
    ∃ (t : Source × Batch → ℕ) (C e : ℕ), M.Runs run t ∧
      ∀ x, t x ≤ C * (Guarded.factor x.1.1 * (measure x + 1))^e :=
  Targets.post_time (f := fun x : Packet × Batch => reply x.1 x.2) pts_reply

def allowance (b : ℕ) := (3*b+2)^(73*(3*b+1))

theorem factor_le (P : Poset) : Guarded.factor P ≤ allowance (parameter P) := by
  have le := (sandwich P).2.trans (Nat.sub_le _ _)
  unfold Guarded.factor allowance
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right le 2) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 73 (Nat.succ_le_succ le)))

noncomputable def byWidth : Parameterized where
  I := Source × Batch
  size := measure
  param := fun x => parameter x.1.1

theorem signed_fpt (M : CostModel) : FPTComputable M byWidth run := by
  obtain ⟨t,C,e,h,bound⟩ := run_time M
  refine ⟨t,h,fun b => C * allowance b ^ e,e,fun x => (bound x).trans ?_⟩
  change _ ≤ C * allowance (parameter x.1.1)^e * (measure x + 1)^e
  rw [Nat.mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (factor_le x.1.1)) _)

end HasseJump.Clique.Biclique
