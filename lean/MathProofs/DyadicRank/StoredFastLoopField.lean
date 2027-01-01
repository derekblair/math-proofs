import MathProofs.DyadicRank.StoredFastLoopPivot
import MathProofs.DyadicRank.StoredPivotColumn

/-! The selector stores natural words, including the extra modulus in
the subtraction. Powering stops at the binary length of the prime. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot
variable {q a : ℕ} [hq : Fact q.Prime]

theorem power_eq (x : ZMod q) (d e : ℕ) (he : e < 2^d) :
    power q d x.val e = (x^e).val := by
  induction d generalizing x e with
  | zero =>
    rw [pow_zero] at he
    rw [power, show e = 0 by omega, pow_zero, ZMod.val_one'' hq.out.ne_one]
  | succ d ih =>
    rw [pow_succ] at he
    rw [power, ← ZMod.val_mul, ih (x*x) (e/2) (by omega), ← sq, ← pow_mul]
    split
    · rw [show 2 * (e/2) = e by omega]
    · rw [← ZMod.val_mul, ← pow_succ, show 2 * (e/2) + 1 = e by omega]

theorem inverse_eq (x : ZMod q) (hx : x ≠ 0) :
    power q (Batch.bits q) x.val (q-2) = (x⁻¹).val := by
  have h := hq.out.two_le
  have he : x^(q-2) = x⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show q-2+1 = q-1 by omega, ZMod.pow_card_sub_one_eq_one hx]
  rw [power_eq x _ _ ((Nat.sub_le ..).trans_lt (Batch.lt_two_pow q)), he]

theorem difference (x y : ZMod q) :
    (x.val + q - y.val) % q = (x-y).val := by
  have hy := y.val_lt
  rw [← ZMod.val_natCast, Nat.cast_sub (by omega : y.val ≤ x.val + q),
    Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem read_cell {n : ℕ} (f : Fin n → ℕ) (k : ℕ) (hk : k < n) :
    cell (Array.ofFn f) k = f ⟨k,hk⟩ := by
  simp [cell, Array.getElem?_eq_getElem, hk]

def Holds (m : Array ℕ) (P : Matrix (Fin a) (Fin a) (ZMod q)) :=
  ∀ x y : Fin a, cell m (x.val*a+y.val) = (P x y).val

theorem initial (a : ℕ) : Holds (identity a) (1 : Matrix (Fin a) (Fin a) (ZMod q)) := by
  intro x y
  rw [identity, read_cell _ _ (hit_key_lt (le_refl _) x.isLt y.isLt)]
  simp only [hit_key_div (by omega : 0 < a) y.isLt, hit_key_mod y.isLt, Matrix.one_apply,
    ← Fin.ext_iff]
  split <;> simp [ZMod.val_one'' hq.out.ne_one]

theorem advance {m v : Array ℕ} {P : Matrix (Fin a) (Fin a) (ZMod q)}
    {w : Fin a → ZMod q} (hm : Holds m P) (hv : ∀ x : Fin a, cell v x.val = (w x).val)
    (i : Fin a) (hi : w i ≠ 0) :
    Holds (update q a m v i.val) (StoredPivot.update P w (fun k => P i k / w i)) := by
  intro x y
  unfold update
  simp only [hv i, inverse_eq _ hi]
  rw [read_cell _ _ (hit_key_lt (le_refl _) x.isLt y.isLt)]
  simp only [hit_key_div (by omega : 0 < a) y.isLt, hit_key_mod y.isLt, hm x y, hv x]
  rw [read_cell _ _ y.isLt]
  simp only [hm i y, ← ZMod.val_mul, difference, StoredPivot.update, Matrix.of_apply,
    div_eq_mul_inv]

end DyadicRank.StoredBit.FastLoop.Pivot
