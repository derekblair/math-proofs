import MathProofs.DyadicRank.Screen
import MathProofs.DyadicRank.RemainderTree

/-! Input lengths, direct marking and the actual screened list of
Section 401. Use one extra bit at exact powers of two so even the
product tag (equal to the modulus) fits. -/
namespace DyadicRank.StoredBit
open Batch (bits bits_le bits_mul bits_mono lt_two_pow)

structure Shape where
  n : ℕ
  e : ℕ
  M : ℕ
  p : ℕ

namespace Shape

def logSize (s : Shape) := 2 + bits (s.n + s.e + 1) + bits s.M
def radius (s : Shape) := (s.n * s.M) ^ (2 + s.p)
def count (s : Shape) := bits (2 * s.radius)
def limit (s : Shape) := PrimeTable.limitFor 2 s.count
def digits (s : Shape) := bits s.limit
def screened (s : Shape) := (PrimeTable.find 2 s.count).1

theorem log_min (s : Shape) : 2 ≤ s.logSize := by unfold logSize; omega

theorem digit_value (x : ℕ) : bits x ≤ x := bits_le Nat.lt_two_pow_self

theorem digit_sum (x y : ℕ) : bits (x + y) ≤ bits x + bits y := by
  apply bits_le
  rw [pow_add]
  exact (show x + y + 1 ≤ (x + 1) * (y + 1) by nlinarith).trans
    (Nat.mul_le_mul (lt_two_pow x) (lt_two_pow y))

theorem digit_power (x k : ℕ) : bits (x ^ k) ≤ 1 + k * bits x := by
  induction k with
  | zero => simp only [pow_zero, zero_mul, add_zero]; exact digit_value 1
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (bits_mul _ _).trans ((Nat.add_le_add_right ih _).trans_eq (Nat.add_assoc _ _ _))

theorem count_le (s : Shape) : s.count ≤ (s.p + 4) * s.logSize := by
  have hn := bits_mono (show s.n ≤ s.n + s.e + 1 by omega)
  have hm : bits (s.n * s.M) ≤ s.logSize :=
    (bits_mul _ _).trans (by unfold logSize; omega)
  have hr := (digit_power (s.n * s.M) (2 + s.p)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hm) 1)
  have hl := log_min s
  unfold count radius
  refine (bits_mul _ _).trans ?_
  have h := digit_value 2
  rw [Nat.add_mul] at hr
  rw [Nat.add_mul]
  omega

theorem limit_eq (s : Shape) : s.limit = 8 * (s.count + 2) * (bits (s.count + 1) + 1) := by
  unfold limit PrimeTable.limitFor searchLimit
  rw [show Nat.clog 2 2 = 1 by decide]
  rfl

theorem limit_le (s : Shape) : s.limit ≤ 8 * (s.count + 2) ^ 2 := by
  rw [limit_eq, sq, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (digit_value _))

theorem digits_le (s : Shape) : s.digits ≤ 2 * s.count + 8 := by
  rw [digits, limit_eq]
  refine (bits_mul _ _).trans ?_
  have h₁ := (bits_mul 8 (s.count + 2)).trans (Nat.add_le_add
    (show bits 8 ≤ 4 from bits_le (by decide)) (digit_value _))
  have h₂ := digit_value (bits (s.count + 1) + 1)
  have h₃ := digit_value (s.count + 1)
  omega

theorem screened_eq (s : Shape) : s.screened = moduli 2 s.radius :=
  (PrimeTable.find_spec 2 s.count).1

theorem screened_length (s : Shape) : s.screened.length = s.count := by
  rw [screened_eq]
  exact (moduli_spec 2 s.radius (by decide)).1

theorem screened_fit (s : Shape) {q : ℕ} (hq : q ∈ s.screened) :
    q.Prime ∧ q.Coprime 2 ∧ q < 2 ^ s.digits := by
  rw [screened_eq] at hq
  obtain ⟨hp, ho⟩ := (moduli_spec 2 s.radius (by decide)).2.2.1 q hq
  exact ⟨hp, ho, (prime_bound 2 s.count q hq).trans_lt (lt_two_pow s.limit)⟩

theorem prefix_fit (s : Shape) (xs : List ℕ) (h : List.IsPrefix xs s.screened) :
    xs.prod ≤ 2 ^ (s.digits * s.count) := by
  have aux (ys : List ℕ) (hy : ys ⊆ s.screened) : ys.prod ≤ 2 ^ (s.digits * ys.length) := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.prod_cons, List.length_cons, Nat.mul_succ, pow_add, Nat.mul_comm]
      exact Nat.mul_le_mul (ih (fun _ hm => hy (List.mem_cons_of_mem _ hm)))
        (screened_fit s (hy List.mem_cons_self)).2.2.le
  exact (aux xs h.subset).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (h.length_le.trans_eq s.screened_length)))

theorem screen_range (s : Shape) : s.screened.Pairwise Nat.Coprime ∧
    2 * s.radius < s.screened.prod ∧ s.screened.prod < 2 ^ (s.digits * s.count + 1) := by
  have h := moduli_spec 2 s.radius (by decide)
  have hu := s.prefix_fit s.screened (List.prefix_refl _)
  rw [screened_eq] at hu ⊢
  rw [pow_succ]
  exact ⟨h.2.1, h.2.2.2, by omega⟩

end Shape
end DyadicRank.StoredBit
