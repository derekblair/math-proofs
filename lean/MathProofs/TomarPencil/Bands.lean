import MathProofs.TomarPencil.TapeSound

/-! A bit vector indexed by six base-nine digits. A band selects all
tuples with a chosen digit in a given nine-bit set. The layout of the
vector has no semantic role beyond the bit theorem below. -/
namespace TomarPencil.Bands

/-- Join n little-endian blocks of w bits. -/
def join (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (f n <<< (n*w)) ||| join w f n

theorem bit_join {w : ℕ} {f : ℕ → ℕ} (hw : 0 < w)
    (hf : ∀ r i, w ≤ i → (f r).testBit i = false) (n j : ℕ) :
    (join w f n).testBit j = true ↔ j / w < n ∧ (f (j/w)).testBit (j%w) = true := by
  induction n with
  | zero => simp [join]
  | succ n ih =>
    rw [join,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,ih]
    rcases lt_trichotomy (j/w) n with h|h|h
    · have t := (Nat.div_lt_iff_lt_mul hw).mp h
      simp only [Nat.lt_succ_of_lt h,h,true_and,not_le.mpr t,false_and,false_or]
    · have t := (Nat.le_div_iff_mul_le hw).mp (le_of_eq h.symm)
      rw [Nat.mod_eq_sub_mul_div,h,Nat.mul_comm w n]
      simp [t]
    · have t := (Nat.le_div_iff_mul_le hw).mp h
      rw [Nat.succ_mul] at t
      rw [hf n (j-n*w) (by omega)]
      simp [Nat.not_lt.mpr h,Nat.not_lt.mpr h.le]

/-- Repeat a block nine times per remaining free digit. -/
def stretch : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | n+1, w, x => stretch n (9*w) (join w (fun _ => x) 9)

theorem bit_stretch {w x : ℕ} (hw : 0 < w) (hx : ∀ i, w ≤ i → x.testBit i = false)
    (n j : ℕ) (hj : j < 9^n * w) :
    (stretch n w x).testBit j = true ↔ x.testBit (j%w) = true := by
  induction n generalizing w x with
  | zero =>
    rw [pow_zero,one_mul] at hj
    rw [stretch,Nat.mod_eq_of_lt hj]
  | succ n ih =>
    have e (i) := bit_join (f := fun _ => x) hw (fun _ => hx) 9 i
    have h (i) (hi : 9*w ≤ i) : (join w (fun _ => x) 9).testBit i = false := by
      apply Bool.eq_false_iff.mpr
      intro t
      exact (not_lt.mpr hi) ((Nat.div_lt_iff_lt_mul hw).mp ((e i).mp t).1)
    rw [pow_succ,Nat.mul_assoc] at hj
    rw [stretch,ih (by omega) h hj,e,Nat.mod_mul_left_mod]
    exact and_iff_right ((Nat.div_lt_iff_lt_mul hw).mpr (Nat.mod_lt _ (by omega)))

def paint (s m : ℕ) := join s (fun i => if m.testBit i then 2^s-1 else 0) 9

theorem bit_paint {s : ℕ} (hs : 0 < s) (m j : ℕ) :
    (paint s m).testBit j = true ↔ j < 9*s ∧ m.testBit (j/s) = true := by
  have h (r i : ℕ) (hi : s ≤ i) :
      (if m.testBit r then 2^s-1 else 0 : ℕ).testBit i = false := by
    split
    · rw [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not]
      exact not_lt.mpr hi
    exact Nat.zero_testBit _
  rw [paint,bit_join hs h,Nat.div_lt_iff_lt_mul hs]
  cases e : m.testBit (j/s)
  · simp
  rw [ite_eq_left rfl,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact and_congr_right fun _ => iff_of_true (Nat.mod_lt _ hs) rfl

def band (k m : ℕ) := stretch (5-k) (9 * 9^k) (paint (9^k) m)

theorem bit_band {j k : ℕ} (hj : j < 9^6) (hk : k < 6) (m : ℕ) :
    (band k m).testBit j = true ↔ m.testBit (j / 9^k % 9) = true := by
  have h : 0 < 9^k := Nat.pow_pos (by decide)
  have d (i) := bit_paint h m i
  have t (i) (hi : 9 * 9^k ≤ i) : (paint (9^k) m).testBit i = false := by
    apply Bool.eq_false_iff.mpr
    exact fun r => not_lt.mpr hi ((d i).mp r).1
  have e : 9^(5-k)*(9 * 9^k) = 9^6 := by
    rw [← Nat.mul_assoc,← pow_succ,← pow_add,show 5-k+1+k = 6 by omega]
  rw [band,bit_stretch (by omega) t _ _ (by rw [e]; exact hj),d,
    and_iff_right (Nat.mod_lt _ (by omega)),Nat.mod_mul_left_div_self]

/-- A table of six-column indices as an ordinary natural number. -/
def index (a b c d e f : ℕ) := a + 9*(b + 9*(c + 9*(d + 9*(e + 9*f))))

theorem digits {a b c d e f : ℕ} (ha : a < 9) (hb : b < 9) (hc : c < 9)
    (hd : d < 9) (he : e < 9) (hf : f < 9) :
    let j := index a b c d e f
    j < 9^6 ∧ j / 9^0 % 9 = a ∧ j / 9^1 % 9 = b ∧ j / 9^2 % 9 = c ∧
      j / 9^3 % 9 = d ∧ j / 9^4 % 9 = e ∧ j / 9^5 % 9 = f := by
  dsimp only [index]
  omega

end TomarPencil.Bands
