import MathProofs.HasseJump.ThinBlocks
import MathProofs.HasseJump.CountWord
import MathProofs.HasseJump.Universe

/-! # Variable-length digits and the polynomial part of block sizing -/

namespace HasseJump.Thin.SAT
open HasseTreedepth Param

variable {M : CostModel} {A : Type} [Code A] {D N K : A → ℕ}

private def dropOne (d n _i : ℕ) := n / d

private theorem drops (d n k : ℕ) : (List.range k).foldl (dropOne d) n = n / d^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,
      dropOne,Nat.div_div_eq_div_mul,pow_succ]

theorem pts_shift (d : PTS M D) (n : PTS M N) (k : PTS M K) :
    PTS M fun x => N x / D x ^ K x := by
  have step : PTS M fun p : ℕ × ℕ × ℕ => dropOne p.1 p.2.1 p.2.2 :=
    PTS.snd.fst'.div PTS.fst
  have run : PTS M fun x => (List.range (K x)).foldl (dropOne (D x)) (N x) := by
    refine CountWord.pts_fold dropOne step d n (PTS.range' k) n.2 ?_
    intro x j _
    rw [List.take_range,drops,csize_nat,csize_nat]
    exact Nat.succ_le_succ (Nat.div_le_self _ _)
  exact run.of_eq fun x => (drops _ _ _).symm

theorem pts_place (d : PTS M D) (n : PTS M N) (k : PTS M K) :
    PTS M fun x => digit (D x) (N x) (K x) := (pts_shift d n k).mod d

theorem pts_bits : PTS M bits := by
  have step : PTS M fun p : ℕ × ℕ => decide (p.2 ≤ p.1 / 4^p.2) :=
    PTS.le' PTS.snd (pts_shift (PTS.const 4) PTS.fst PTS.snd)
  exact PTS.length' (PTS.filter₂ (P := fun n k => decide (k ≤ n / 4^k))
    (PTS.range' (PTS.ident.add (PTS.const 1))) step)

theorem pts_blockPower {d : ℕ} (hd : d ≤ 4) : PTS M fun n => d^bits n := by
  have step : PTS M fun p : ℕ × ℕ × ℕ => p.2.1 * p.1 := PTS.snd.fst'.mul PTS.fst
  have size : PolyIn (fun n : ℕ => 8*(n+1)+2) csize :=
    ((PolyIn.const 8).mul PolyIn.self).add (PolyIn.const 2)
  have run : PTS M fun n => powF d (bits n) := by
    refine CountWord.pts_fold (fun b x _ => x*b) step (PTS.const d)
      (PTS.const 1) (PTS.range' pts_bits) size ?_
    intro n j _
    rw [List.take_range,csize_nat]
    change powF d (min j (bits n)) + 1 ≤ _
    rw [powF_eq]
    have h := pow_le_pow_add_one d (min_le_right j (bits n))
    have le : d^bits n ≤ groups n := Nat.pow_le_pow_left hd _
    have := groups_bound n
    omega
  exact run.of_eq fun n => (powF_eq _ _).symm

theorem pts_groups : PTS M groups := pts_blockPower (le_refl 4)

theorem pts_width : PTS M width := (PTS.const 3).mul pts_groups

theorem pts_letters : PTS M letters :=
  ((PTS.const 3).mul (pts_blockPower (by decide : 2 ≤ 4))).sub (PTS.const 1)

end HasseJump.Thin.SAT
