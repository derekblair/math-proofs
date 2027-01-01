import MathProofs.HasseJump.ThinDigitCost

/-! # Writing one grid from a cut vector

The input to this pass includes the unary index of the vector.
Its numerical output agrees with the grid code even on test entries
that refer to no column.
-/

namespace HasseJump.Thin.Palette
open HasseTreedepth Param

def clamp (q d : ℕ) := bif decide (d ≤ q) then d else 0

theorem clamp_eq (q d : ℕ) :
    clamp q d = (decode q d).elim 0 (fun j => j.val+1) := by
  cases d with
  | zero =>
    have bad : ¬ (0 < 0 ∧ 0 ≤ q) := by omega
    rw [clamp,decide_eq_true (Nat.zero_le q),Bool.cond_true,decode,dif_neg bad] <;> rfl
  | succ d =>
    by_cases h : d+1 ≤ q
    · have good : 0 < d+1 ∧ d+1 ≤ q := ⟨Nat.succ_pos d,h⟩
      rw [clamp,decide_eq_true h,Bool.cond_true,decode,dif_pos good] <;> rfl
    · have bad : ¬ (0 < d+1 ∧ d+1 ≤ q) := by omega
      rw [clamp,decide_eq_false h,Bool.cond_false,decode,dif_neg bad] <;> rfl

def table (q a : ℕ) (T : Tests) (z : ℕ) : RawGrid :=
  (q,q+T.length,(List.range (q+T.length)).map fun i =>
    (List.range q).map fun r => clamp q (cell q T i (shade q a z r)))

theorem table_eq (q a : ℕ) (T : Tests) (z : ℕ) : table q a T z = (job q a T z).raw := by
  unfold table
  simp only [← List.map_coe_finRange_eq_range,List.map_map,Function.comp_def,clamp_eq] <;> rfl

variable {M : CostModel} {A : Type} [Code A] {Q B Z I : A → ℕ} {T : A → Tests}

theorem pts_shade (q : PTS M Q) (b : PTS M B) (z : PTS M Z) (i : PTS M I) :
    PTS M fun x => shade (Q x) (B x) (Z x) (I x) := by
  refine PTS.length' (PTS.filter₂
    (P := fun x t => decide (digit (Q x+1) (Z x) t ≤ I x)) (PTS.range' b) ?_)
  exact PTS.le' (SAT.pts_place ((pts_up q).add (PTS.const 1)) (pts_up z) PTS.snd) (pts_up i)

theorem pts_job (q : PTS M Q) (b : PTS M B) (t : PTS M T) (z : PTS M Z) :
    PTS M fun x => job (Q x) (B x) (T x) (Z x) := by
  have m := q.add (PTS.length' t)
  have entries : PTS M fun p : (A × ℕ) × ℕ =>
      clamp (Q p.1.1) (cell (Q p.1.1) (T p.1.1) p.1.2
        (shade (Q p.1.1) (B p.1.1) (Z p.1.1) p.2)) := by
    have r : PTS M fun p : (A × ℕ) × ℕ => Q p.1.1 := pts_up (pts_up q)
    have i : PTS M fun p : (A × ℕ) × ℕ => p.1.2 := PTS.fst.snd'
    have v := pts_shade r (pts_up (pts_up b)) (pts_up (pts_up z)) PTS.snd
    have s := PTS.getD' (pts_up (pts_up t)) (i.sub r) []
    have d := PTS.cond' (PTS.lt' i r) (i.add (PTS.const 1)) (PTS.getD' s v 0)
    exact PTS.cond' (PTS.le' d r) d (PTS.const 0)
  have out : PTS M fun x => table (Q x) (B x) (T x) (Z x) := by
    refine q.pair (m.pair (PTS.map₂ (F := fun x i => (List.range (Q x)).map fun r =>
      clamp (Q x) (cell (Q x) (T x) i (shade (Q x) (B x) (Z x) r))) (PTS.range' m) ?_))
    exact PTS.map₂ (F := fun (p : A × ℕ) r => clamp (Q p.1) (cell (Q p.1) (T p.1)
      p.2 (shade (Q p.1) (B p.1) (Z p.1) r))) (PTS.range' (pts_up q)) entries
  have raw : PTS M fun x => (job (Q x) (B x) (T x) (Z x)).raw :=
    out.of_eq fun x => (table_eq _ _ _ _).symm
  exact raw.recode fun _ => rfl

end HasseJump.Thin.Palette
