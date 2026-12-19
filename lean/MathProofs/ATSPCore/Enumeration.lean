import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Count physical branch guesses times the leading term of the
midpoint recursion. These bounds do not charge the port witnesses. -/
namespace ATSPCore
open Finset

variable {p m h d s : ℕ}

/-- For each pair of run counts, sum over exit, suffix and sink sets. -/
def branch (p m d s : ℕ) : ℚ :=
  p.choose (d+s) * ((d+s).choose d : ℚ) * m.choose d * 4^(m+s)

lemma choose_mono_left {j : ℕ} (hj : j ≤ h) (hp : 2*h ≤ p) :
    p.choose j ≤ p.choose h := by
  induction h, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ h _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma binom_term {j n : ℕ} (hj : j ≤ n) {t : K} (ht : 0 < t) :
    (n.choose j : K) * t^j ≤ (1+t)^n := by
  rw [add_comm,add_pow,mul_comm]
  simp only [one_pow,mul_one]
  exact single_le_sum (f := fun i => t^i * (n.choose i : K)) (fun i _ => by positivity)
    (mem_range.mpr (by omega))

lemma tilt (hp : 2*h ≤ p) (hh : d+s ≤ h) (hm : d ≤ m)
    {t : K} (ht : 0 < t) :
    (branch p m d s : K) ≤ (p.choose h : K) * 4^(m+h) * (1+t)^h * (1+1/(4*t))^m := by
  unfold branch
  simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
  have a : (p.choose (d+s) : K) ≤ p.choose h := by exact_mod_cast choose_mono_left hh hp
  have b : ((d+s).choose d : K) ≤ h.choose d := by exact_mod_cast Nat.choose_le_choose d hh
  have c : (4:K)^(m+s+d) ≤ 4^(m+h) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e : (4:K)^d * t^d * (1/(4*t))^d = 1 := by
    rw [← mul_pow,← mul_pow,mul_one_div_cancel (by positivity),one_pow]
  calc
    _ ≤ (p.choose h : K) * h.choose d * m.choose d * 4^(m+s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul a b (by positivity) (by positivity)) (by positivity)) (by positivity)
    _ = (p.choose h : K) * 4^(m+s+d) * (h.choose d * t^d) *
        (m.choose d * (1/(4*t))^d) := by
      rw [pow_add _ (m+s)]
      calc
        _ = ((p.choose h : K) * h.choose d * m.choose d * 4^(m+s)) * ((4:K)^d * t^d * (1/(4*t))^d) := (mul_one _).symm.trans (by rw [e])
        _ = _ := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left c (by positivity))
      (binom_term (by omega) ht) (by positivity) (by positivity))
      (binom_term hm (by positivity)) (by positivity) (by positivity)

end

lemma branch_tilt (hp : 2*h ≤ p) (hh : d+s ≤ h) (hm : d ≤ m)
    {t : ℚ} (ht : 0 < t) :
    branch p m d s ≤ (p.choose h : ℚ) * 4^(m+h) * (1+t)^h * (1+1/(4*t))^m := by
  simpa only [Rat.cast_id] using tilt hp hh hm ht

lemma plain (hp : 2*m ≤ p) (hh : d+s ≤ m) :
    branch p m d s ≤ (p.choose m : ℚ) * 36^m := by
  refine (branch_tilt hp hh (by omega) (by norm_num : (0:ℚ) < 1/2)).trans_eq ?_
  rw [pow_add,mul_assoc _ ((4:ℚ)^m * _),mul_assoc,← mul_pow,← mul_pow,← mul_pow]
  norm_num

lemma depth_one (hp : 4*m ≤ p) (hh : d+s ≤ 2*m) (hm : d ≤ m) :
    branch p m d s ≤ (p.choose (2*m) : ℚ) * (14872/75)^m := by
  refine (branch_tilt (by omega : 2*(2*m) ≤ p) hh hm (by norm_num : (0:ℚ) < 3/10)).trans_eq ?_
  rw [show m+2*m = 3*m by omega,pow_mul,pow_mul _ 2,mul_assoc _ (_^m),
    mul_assoc,← mul_pow,← mul_pow]
  norm_num

/-- Tilt the remaining binomial factor, allowing h = r*m. -/
lemma last_tilt {r : ℕ} (hp : r*m ≤ p) {x c : ℚ} (hx : 0 < x) (hc : 0 ≤ c) :
    (p.choose (r*m) : ℚ) * c^m ≤ (c/x^r)^m * (1+x)^p := by
  rw [div_pow,← pow_mul,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ = c^m * ((p.choose (r*m) : ℚ) * x^(r*m)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (binom_term hp hx) (by positivity)

/-- A rational certificate at M outside and P core vertices applies to
every population with at least that core fraction. -/
lemma proportion {M P : ℕ} (hn : 0 < M+P) (hm : m*P ≤ M*p)
    {A B b : ℚ} (hb : 0 ≤ b) (hB : 0 ≤ B) (hA : B ≤ A)
    (he : A^M * B^P ≤ b^(M+P)) : A^m * B^p ≤ b^(m+p) := by
  have ha := hB.trans hA
  let k := M*p-m*P
  have e₁ : M*(m+p) = m*(M+P)+k := by
    rw [mul_add,mul_add m,mul_comm M m,add_assoc]
    unfold k
    rw [Nat.add_sub_of_le hm]
  have e₂ : p*(M+P) = P*(m+p)+k := by
    rw [mul_add,mul_add P,mul_comm p M,mul_comm p P,mul_comm P m]
    unfold k
    omega
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  calc
    _ = A^(m*(M+P)) * B^(P*(m+p)) * B^k := by
      rw [mul_pow,← pow_mul,← pow_mul,e₂,pow_add,mul_assoc]
    _ ≤ A^(m*(M+P)) * B^(P*(m+p)) * A^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hA _) (by positivity)
    _ = (A^M * B^P)^(m+p) := by
      rw [mul_pow,← pow_mul,← pow_mul,e₁,pow_add,mul_right_comm]
    _ ≤ (b^(M+P))^(m+p) := pow_le_pow_left₀ (by positivity) he _
    _ = _ := by rw [← pow_mul,← pow_mul,mul_comm (M+P)]

end ATSPCore
