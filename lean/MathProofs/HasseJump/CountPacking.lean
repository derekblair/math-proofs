import MathProofs.HasseJump.CountWord
import MathProofs.HasseTreedepth.WeftCliqueWide

/-! # Reading fixed-width fields of a packed histogram

The arithmetic treats the counts as digits in base 2^m. The machine reads
only the requested m bits, with zero padding beyond the supplied word.
-/

namespace HasseJump.CountWord
open Binary (Word value)
open HasseTreedepth Param

def block (m j : ℕ) (w : Word) : Word := takeB m (w.drop (j*m))

theorem block_length (m j : ℕ) (w : Word) : (block m j w).length = m := by
  rw [block,takeB,List.length_map,List.length_range]

theorem pts_block {A : Type} [Code A] {M : CostModel} {m j : A → ℕ} {w : A → Word}
    (p : PTS M m) (a : PTS M j) (b : PTS M w) :
    PTS M fun i => block (m i) (j i) (w i) := by
  have scan : PTS M fun i => (List.range (m i)).map fun k =>
      (w i).getD (j i * m i + k) false :=
    PTS.map₂ (F := fun i k => (w i).getD (j i * m i + k) false) (PTS.range' p)
      (PTS.getD' (pts_up b) ((pts_up (a.mul p)).add PTS.snd) false)
  exact scan.of_eq fun _ => by
    simp only [block,takeB,List.getD_eq_getElem?_getD,List.getElem?_drop]

private theorem sum_eq_numOf (b l : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ Finset.range l, f j * b^j) = Param.numOf b l f := by
  induction l with
  | zero => simp [Param.numOf_zero]
  | succ l ih => rw [Finset.sum_range_succ,Param.numOf_succ,ih]

theorem packed_lt {m : ℕ} {f : ℕ → ℕ} (small : ∀ j, f j < 2^m) (l : ℕ) :
    (∑ j ∈ Finset.range l, f j * (2^m)^j) < 2^(l*m) := by
  rw [sum_eq_numOf,Nat.mul_comm l m,pow_mul]
  exact Param.numOf_lt (show 0 < 2^m from Nat.pow_pos (by decide)) l f small

private theorem value_drop (w : Word) (k : ℕ) :
    value (w.drop k) = value w / 2^k := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',← Nat.div_div_eq_div_mul]
    cases w with
    | nil => simp [Binary.value]
    | cons b w =>
      rw [List.drop_succ_cons,show value (b :: w) = b.toNat + 2 * value w from rfl,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2),
        Nat.div_eq_of_lt (show b.toNat < 2 by cases b <;> decide),zero_add]
      exact ih w

/-- The input may omit high zero bits or include extra zero padding. -/
theorem block_eq {m l : ℕ} {f : ℕ → ℕ} {w : Word}
    (small : ∀ j, f j < 2^m)
    (eq : value w = ∑ j ∈ Finset.range l, f j * (2^m)^j) {j : ℕ} (hj : j < l) :
    value (block m j w) = f j := by
  have d : value (w.drop (j*m)) % 2^m = f j := by
    rw [value_drop,eq,sum_eq_numOf,Nat.mul_comm j m,pow_mul]
    exact Param.digit_numOf (show 0 < 2^m from Nat.pow_pos (by decide)) l f small hj
  have r : value (block m j w) % 2^m = value (w.drop (j*m)) % 2^m :=
    Int.natCast_modEq_iff.mp (reduce m (w.drop (j*m)))
  refine exact_value ?_ ?_ (small j)
  · exact Int.natCast_modEq_iff.mpr (r.trans (d.trans (Nat.mod_eq_of_lt (small j)).symm))
  · exact (block_length m j w).le

end HasseJump.CountWord
