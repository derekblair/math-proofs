import MathProofs.PolyspacePoset.BitAdder

/-! Word multiplication on addressed bits. Process higher columns
first. Double their result, then conditionally add the input. The
two branches rejoin with the result at the same address. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n a i b k : ℕ} {m : Memory}

def zeroWord (n b : ℕ) := emitList b ((binary (digits n) 0).map Formula.const)

theorem zero_word (n b : ℕ) (m : Memory) :
    Returns m b (binary (digits n) (0 : Word n).val) (digits n+1) (digits n+1)
      (run (zeroWord n b) m) := by
  have h := emit_map m (binary (digits n) 0) Formula.const id (b := b) (k := 1)
    (fun _ _ => ⟨Nat.zero_le _,le_rfl⟩) (fun _ _ => rfl)
  simp only [List.map_id_fun,id_eq,Nat.mul_one,binary_size] at h
  rw [ZMod.val_zero]
  exact h.weaken (Nat.le_succ _) le_rfl

def timesBit (n a i b : ℕ) :=
  let w := digits n
  Code.branch i (call (wordAdd n a (b+w) (b+(w+w))) (b+(w+w)) b w) (transfer (b+w) b w)

def timesCode (n a i b : ℕ) : ℕ → Code
  | 0 => zeroWord n b
  | k+1 =>
    .seq (.seq (timesCode n a (i+1) b k) (wordAdd n b b (b+digits n))) (timesBit n a i b)

def timesFee (n k : ℕ) :=
  digits n + 1 + k*(2*adderFee (digits n)+digits n+1)

def timesSpace (n : ℕ) := 2*digits n+adderFee (digits n)+1

theorem bit_product (x : Word n) (y : ℕ) :
    let t := x * (↑(y/2) : Word n)
    (if y%2 = 1 then x+(t+t) else t+t) = x * (↑y : Word n) := by
  have e : (y : Word n) = (↑(y%2) : Word n) + 2 * ↑(y/2) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → Word n) (Nat.mod_add_div y 2).symm
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one y with h|h <;> simp [h] <;> ring

theorem times_bit {x z : Word n}
    (hx : Holds m a (binary (digits n) x.val)) (hz : Holds m (b+digits n) (binary (digits n) z.val))
    (ha : a+digits n ≤ b) (hi : i < b) :
    Returns m b (binary (digits n) (if m i then x+z else z).val)
      (1+(adderFee (digits n)+digits n)) (timesSpace n) (run (timesBit n a i b) m) := by
  apply Returns.test hi
  cases e : m i with
  | false =>
    have t := copy_high (b := b) (s := timesSpace n) hz (by rw [binary_size])
      (by rw [binary_size]; unfold timesSpace; omega)
    rw [binary_size] at t
    exact t.weaken (Nat.le_add_left ..) le_rfl
  | true =>
    have t := word_add (b := b+(digits n+digits n)) hx hz (by omega) (by omega)
    have w := t.pull (b := b) (k := digits n+digits n) (by rw [binary_size]; omega)
    rw [binary_size] at w
    exact w.weaken le_rfl (by unfold timesSpace; omega)

theorem times_ok {x : Word n} {y : ℕ} (hx : Holds m a (binary (digits n) x.val))
    (hy : Holds m i (binary k y)) (ha : a+digits n ≤ b) (hi : i+k ≤ b) (fit : y < 2^k) :
    Returns m b (binary (digits n) (x*(y:Word n)).val)
      (timesFee n k) (timesSpace n) (run (timesCode n a i b k) m) := by
  induction k generalizing y i with
  | zero =>
    rw [pow_zero] at fit
    rw [show y = 0 by omega,Nat.cast_zero,mul_zero,timesCode]
    exact (zero_word n b m).weaken (by simp [timesFee]) (by unfold timesSpace; omega)
  | succ k ih =>
    rw [binary,Holds.cons] at hy
    rw [pow_succ] at fit
    have u := ih hy.2 (by omega) ((Nat.div_lt_iff_lt_mul (by decide)).mpr fit)
    have v := word_add u.out u.out le_rfl le_rfl
    have p := u.pair (by rw [binary_size]; exact v :
      Returns _ (b+(binary (digits n) (x*(↑(y/2):Word n)).val).length)
        _ _ _ (run (wordAdd n b b (b+digits n)) _))
    rw [binary_size] at p
    have z := times_bit (hx.agree p.pre (by rw [binary_size]; exact ha)) v.out ha
      (show i < b by omega)
    rw [← p.pre i (by omega),hy.1] at z
    simp only [decide_eq_true_eq,bit_product] at z
    rw [timesCode]
    exact (p.next z).weaken (by unfold timesFee; rw [Nat.succ_mul k]; omega)
      (by unfold timesSpace; omega)

theorem word_mul {x y : Word n} (hx : Holds m a (binary (digits n) x.val))
    (hy : Holds m i (binary (digits n) y.val)) (ha : a+digits n ≤ b) (hi : i+digits n ≤ b) :
    Returns m b (binary (digits n) (x*y).val) (timesFee n (digits n)) (timesSpace n)
      (run (timesCode n a i b (digits n)) m) := by
  have h := times_ok hx hy ha hi (ZMod.val_lt y)
  rwa [ZMod.natCast_zmod_val] at h

theorem times_poly :
    Poly (fun n => timesFee n (digits n)) ∧ Poly timesSpace := by
  have d := digits_poly
  have t := d.mul (d.add (.const 44))
  exact ⟨(d.add (.const 1)).add (d.mul ((((Poly.const 2).mul t).add d).add (.const 1))),
    (((Poly.const 2).mul d).add t).add (.const 1)⟩

end PolyspacePoset.Store
