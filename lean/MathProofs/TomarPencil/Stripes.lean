import MathProofs.TomarPencil.TapeSound

/-! Correctness of the parallel comparisons in a projection table.
The low bit at position 4j tests the j-th four-bit field. -/
namespace TomarPencil.ExactCover.Tape

private def copies : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + 16*copies n

private theorem copies_eq (n : ℕ) : 2^(4*n) = 1 + 15*copies n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,pow_add,ih,copies]
    omega

private theorem repeated {v n j : ℕ} (h : v < 16) (k : j < n) :
    ((v*copies n) >>> (4*j)) % 16 = v := by
  have step (n) : v*copies (n+1) = v + 16*(v*copies n) := by
    rw [copies]
    exact (Nat.mul_add v 1 (16*copies n)).trans
      (congrArg₂ Nat.add (Nat.mul_one v) (Nat.mul_left_comm v 16 _))
  induction j generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [step, Nat.mul_zero,
        Nat.shiftRight_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [step,Nat.mul_succ,
        Nat.add_comm (4*j),Nat.shiftRight_add,Nat.shiftRight_eq_div_pow (v+_) 4,
        show 2^4 = 16 by decide,Nat.add_mul_div_left _ _ (by decide : 0 < 16),
        Nat.div_eq_of_lt h,Nat.zero_add]
      exact ih (by omega)

private theorem low_four (s : ℕ) :
    s % 16 = 0 ↔ s.testBit 0 = false ∧ s.testBit 1 = false ∧ s.testBit 2 = false ∧
      s.testBit 3 = false := by
  rw [show 16 = 2^4 by decide]
  constructor
  · intro e
    have t (j) (hj : j < 4) : s.testBit j = false := by
      have k := congrArg (fun x : ℕ => x.testBit j) e
      simpa only [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,Nat.zero_testBit] using k
    exact ⟨t 0 (by decide),t 1 (by decide),t 2 (by decide),t 3 (by decide)⟩
  rintro ⟨a,b,c,d⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.zero_testBit]
  by_cases h : i < 4
  · rw [decide_eq_true h,Bool.true_and]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl|rfl|rfl|rfl <;> assumption
  rw [decide_eq_false h,Bool.false_and]

private theorem fold_bits (s i : ℕ) :
    let u := s ||| (s >>> 1)
    (u ||| (u >>> 2)).testBit i = false ↔ (s >>> i) % 16 = 0 := by
  dsimp only
  rw [low_four]
  simp only [Nat.testBit_or,Nat.testBit_shiftRight,Nat.add_zero,
    Nat.add_comm 1 i,Nat.add_comm 2 i,show 1+(i+2) = i+3 by omega]
  cases (s.testBit i) <;> cases (s.testBit (i+1)) <;> cases (s.testBit (i+2)) <;>
    cases (s.testBit (i+3)) <;> decide

private theorem xor_zero (a b : ℕ) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro e
    have t := congrArg (fun x : ℕ => x ^^^ b) e
    simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using t
  rintro rfl
  exact Nat.xor_self _

variable (D : Tape) {j : ℕ}
theorem digit_flags (h : j < D.width) {v : ℕ} (hv : v < 16) :
    ((v * D.flags) >>> (4*j)) % 16 = v := by
  have e : D.flags = copies D.width := by rw [flags,copies_eq]; omega
  rw [e]
  exact repeated hv h

theorem flag (h : j < D.width) : D.flags.testBit (4*j) = true := by
  have k := D.digit_flags h (by decide : 1 < 16)
  rw [one_mul,Nat.shiftRight_eq_div_pow] at k
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  omega

theorem column_iff (h : j < D.width) (p : ℕ) :
    (D.column p).testBit (4*j) = true ↔ D.digit j (p/9) = p%9 := by
  let t := (D.data >>> (4 * D.width * (p / 9))) ^^^ (p % 9 * D.flags)
  let u := t ||| (t >>> 1)
  have k : (D.column p).testBit (4*j) = true ↔ (u ||| (u >>> 2)).testBit (4*j) = false := by
    change (D.flags ^^^ ((u ||| (u >>> 2)) &&& D.flags)).testBit (4*j) = true ↔ _
    rw [Nat.testBit_xor,Nat.testBit_and,D.flag h]
    cases (u ||| (u >>> 2)).testBit (4*j) <;> decide
  have aux := fold_bits t (4*j)
  dsimp only at aux
  rw [k,aux]
  unfold t
  rw [Nat.shiftRight_xor_distrib,show 16 = 2^4 by decide,Nat.xor_mod_two_pow,
    xor_zero,show 2^4 = 16 by decide,D.digit_flags h (by omega),← Nat.shiftRight_add,
    digit,Nat.mul_add,Nat.mul_assoc]

end TomarPencil.ExactCover.Tape
