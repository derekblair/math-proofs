import HasseMinorSigns

/-! Small integer determinants for the larger grid selections. Expand
a row at a time. Passing the surviving columns separately lets different
cofactors use the same final three columns without building index lists. -/
namespace HasseCounting.Stack.Minor
set_option maxHeartbeats 1600000

private def tailCol {n : ℕ} (a : Fin (n+1) → ℤ) : Fin n → ℤ := fun i => a i.succ

private def three (a b c : Fin 3 → ℤ) :=
  a 0 * (b 1 * c 2 - c 1 * b 2) - b 0 * (a 1 * c 2 - c 1 * a 2) +
    c 0 * (a 1 * b 2 - b 1 * a 2)

private def four (a b c d : Fin 4 → ℤ) :=
  (-1)^0 * a 0 * three (tailCol b) (tailCol c) (tailCol d) +
  ((-1)^1 * b 0 * three (tailCol a) (tailCol c) (tailCol d) +
  ((-1)^2 * c 0 * three (tailCol a) (tailCol b) (tailCol d) +
   (-1)^3 * d 0 * three (tailCol a) (tailCol b) (tailCol c)))

private def five (a b c d e : Fin 5 → ℤ) :=
  (-1)^0 * a 0 * four (tailCol b) (tailCol c) (tailCol d) (tailCol e) +
  ((-1)^1 * b 0 * four (tailCol a) (tailCol c) (tailCol d) (tailCol e) +
  ((-1)^2 * c 0 * four (tailCol a) (tailCol b) (tailCol d) (tailCol e) +
  ((-1)^3 * d 0 * four (tailCol a) (tailCol b) (tailCol c) (tailCol e) +
   (-1)^4 * e 0 * four (tailCol a) (tailCol b) (tailCol c) (tailCol d))))

private def six (a b c d e f : Fin 6 → ℤ) :=
  (-1)^0 * a 0 * five (tailCol b) (tailCol c) (tailCol d) (tailCol e) (tailCol f) +
  ((-1)^1 * b 0 * five (tailCol a) (tailCol c) (tailCol d) (tailCol e) (tailCol f) +
  ((-1)^2 * c 0 * five (tailCol a) (tailCol b) (tailCol d) (tailCol e) (tailCol f) +
  ((-1)^3 * d 0 * five (tailCol a) (tailCol b) (tailCol c) (tailCol e) (tailCol f) +
  ((-1)^4 * e 0 * five (tailCol a) (tailCol b) (tailCol c) (tailCol d) (tailCol f) +
   (-1)^5 * f 0 * five (tailCol a) (tailCol b) (tailCol c) (tailCol d) (tailCol e)))))

private theorem det_three (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.det = three (A · 0) (A · 1) (A · 2) := by
  rw [Matrix.det_fin_three, three]
  ring

private theorem det_four (A : Matrix (Fin 4) (Fin 4) ℤ) :
    A.det = four (A · 0) (A · 1) (A · 2) (A · 3) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, det_three] <;> rfl

private theorem det_five (A : Matrix (Fin 5) (Fin 5) ℤ) :
    A.det = five (A · 0) (A · 1) (A · 2) (A · 3) (A · 4) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, det_four] <;> rfl

private theorem det_six (A : Matrix (Fin 6) (Fin 6) ℤ) :
    A.det = six (A · 0) (A · 1) (A · 2) (A · 3) (A · 4) (A · 5) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, det_five] <;> rfl

/-- Only orders 3 to 6 occur in the remaining masks. -/
def largeDet (n : ℕ) (A : ℕ → ℕ → ℤ) : ℤ :=
  match n with
  | 3 => three (fun i => A i 0) (fun i => A i 1) (fun i => A i 2)
  | 4 => four (fun i => A i 0) (fun i => A i 1) (fun i => A i 2) (fun i => A i 3)
  | 5 => five (fun i => A i 0) (fun i => A i 1) (fun i => A i 2) (fun i => A i 3)
      (fun i => A i 4)
  | 6 => six (fun i => A i 0) (fun i => A i 1) (fun i => A i 2) (fun i => A i 3)
      (fun i => A i 4) (fun i => A i 5)
  | _ => 0

theorem largeDet_eq {n : ℕ} (lo : 3 ≤ n) (hi : n ≤ 6) (A : ℕ → ℕ → ℤ) :
    largeDet n A = (Matrix.of fun i j : Fin n => A i j).det := by
  interval_cases n
  · rw [det_three] <;> rfl
  · rw [det_four] <;> rfl
  · rw [det_five] <;> rfl
  · rw [det_six] <;> rfl

end HasseCounting.Stack.Minor
