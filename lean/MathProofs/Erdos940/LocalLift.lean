import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.GCD.Basic

namespace LocalObstruction

theorem congruence_linear_plus_multiple (p a : ℕ) (hcop : p.Coprime a)
    (f : ℕ → ℕ) (stable : ∀ m x y, x ≡ y [MOD m] → f x ≡ f y [MOD m])
    (k x y : ℕ) (eq : a * x + p * f x ≡ a * y + p * f y [MOD p ^ k]) :
    x ≡ y [MOD p ^ k] := by
  induction k with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    have powD : p ^ k ∣ p ^ (k + 1) := by rw [pow_succ]; exact dvd_mul_right _ _
    have last := ih (eq.of_dvd powD)
    have term : p * f x ≡ p * f y [MOD p ^ (k + 1)] := by
      simpa only [pow_succ, mul_comm (p ^ k)] using (stable _ _ _ last).mul_left' p
    have aa := term.add_right_cancel eq
    have cg : (p ^ (k + 1)).gcd a = 1 := hcop.pow_left _
    exact Nat.ModEq.cancel_left_of_coprime cg aa

theorem lifting_permutation (p a : ℕ) (hp : 0 < p) (hcop : p.Coprime a)
    (f : ℕ → ℕ) (stable : ∀ m x y, x ≡ y [MOD m] → f x ≡ f y [MOD m])
    (k : ℕ) : Function.Bijective (fun x : Fin (p ^ k) =>
      (⟨(a * x.val + p * f x.val) % p ^ k, Nat.mod_lt _ (Nat.pow_pos hp)⟩ : Fin (p ^ k))) := by
  have inj : Function.Injective (fun x : Fin (p ^ k) =>
      (⟨(a * x.val + p * f x.val) % p ^ k, Nat.mod_lt _ (Nat.pow_pos hp)⟩ : Fin (p ^ k))) := by
    intro x y h
    have h0 : a * x.val + p * f x.val ≡ a * y.val + p * f y.val [MOD p ^ k] := congrArg Fin.val h
    have h1 := congruence_linear_plus_multiple p a hcop f stable k x.val y.val h0
    apply Fin.ext
    simpa [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using h1
  exact ⟨inj, Finite.surjective_of_injective inj⟩

def powerTail : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, z => r + powerTail r z + z * powerTail r z

theorem power_tail_formula (r z : ℕ) :
    (1 + z) ^ r = 1 + r * z + z ^ 2 * powerTail r z := by
  induction r with
  | zero => simp [powerTail]
  | succ r ih =>
    rw [pow_succ, ih]
    simp only [powerTail]
    ring

theorem power_tail_stable (r m x y : ℕ) (h : x ≡ y [MOD m]) :
    powerTail r x ≡ powerTail r y [MOD m] := by
  induction r with
  | zero => exact Nat.ModEq.refl 0
  | succ r ih => exact ((Nat.ModEq.refl r).add ih).add (h.mul ih)

def remTerm (p e u d y : ℕ) : ℕ :=
  d * y ^ 2 * powerTail (p ^ e * u) (p ^ (e + 1) * y)

theorem rem_stable (p e u d m x y : ℕ) (h : x ≡ y [MOD m]) :
    remTerm p e u d x ≡ remTerm p e u d y [MOD m] := by
  unfold remTerm
  exact ((Nat.ModEq.refl _).mul (h.pow _)).mul (power_tail_stable _ _ _ _ (h.mul_left _))

theorem binomial_first_lift (p e u d y : ℕ) :
    d * (1 + p ^ (e + 1) * y) ^ (p ^ e * u) =
      d + p ^ (2 * e + 1) * (d * u * y + p * remTerm p e u d y) := by
  rw [power_tail_formula, remTerm]
  have a : p ^ e * p ^ (e + 1) = p ^ (2 * e + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have b : p ^ (e + 1) * p ^ (e + 1) = p ^ (2 * e + 1) * p := by
    rw [← pow_add, ← pow_succ]
    congr 1
    omega
  calc
    _ = d + (p ^ e * p ^ (e + 1)) * (d * u * y) +
        (p ^ (e + 1) * p ^ (e + 1)) * (d * y ^ 2 * powerTail (p ^ e * u) (p ^ (e + 1) * y)) := by
        ring
    _ = _ := by rw [a, b]; ring

theorem normalized_binomial_permutation (p e u d k : ℕ) (hp : 0 < p)
    (h : p.Coprime (d * u)) :
    Function.Bijective (fun y : Fin (p ^ k) =>
      (⟨(d * u * y.val + p * remTerm p e u d y.val) % p ^ k,
        Nat.mod_lt _ (Nat.pow_pos hp)⟩ : Fin (p ^ k))) :=
  lifting_permutation p (d * u) hp h (remTerm p e u d)
    (fun m x y hxy => rem_stable p e u d m x y hxy) k

end LocalObstruction
