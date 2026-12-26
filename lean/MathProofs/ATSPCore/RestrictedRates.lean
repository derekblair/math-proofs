import MathProofs.ATSPCore.Restricted
import MathProofs.ATSPCore.CallRates

/-! The after-slack bases of the three restrictive tables. The restricted
schedule enumerates one profile table per joint-type count and runs the
recursion overhead on each layer, so its cost expression is the leading sum
`specialSum` times the number of profile tables times `Stream.overhead`. The
profile count is at most `(n+1)^(ab)` by `profiles_card`. Under the same
large-input condition `Room` used for the main schedule, with the width
parameter `a*(b+1)`, the profile count and the recursion overhead together are
absorbed by `(1+1/4096)^n`. Multiplying the pre-overhead bases `1.84`, `1.87`,
`1.992` at 90% core by that slack gives the after-slack bases `1.85`, `1.875`,
`1.995`. These are bounds on the cost expression, not on a built program: the
cover, matching, transport and color specializations themselves remain written
proofs. -/
noncomputable section
namespace ATSPCore
open Finset
open scoped Classical

variable {n m a b p L : ℕ}

/-- The overhead of a restricted optimization: one recursion-overhead charge per
profile table, with the profile tables of shape `a × b` and total at most `n`. -/
def restrictedOverhead (n m a b L : ℕ) : ℕ :=
  Fintype.card (Profiles a b n) * Stream.overhead n m a L

/-- The profile count is at most `(n+1)^(ab)`, so the restricted overhead is at
most `(n+1)^(ab)` times the recursion overhead. -/
lemma restrictedOverhead_le (n m a b L : ℕ) :
    restrictedOverhead n m a b L ≤ (n+1)^(a*b) * Stream.overhead n m a L := by
  unfold restrictedOverhead
  exact Nat.mul_le_mul_right _ (profiles_card a b n)

/-- Under `Room n (a*(b+1))` the profile count and the recursion overhead fit
the slack `(1+1/4096)^n`. The width parameter `a*(b+1)` dominates both `ab`
(the profiles) and `a` (the overhead): `ab + 68a ≤ 68a(b+1)`. -/
lemma restricted_absorb {n m a b L : ℕ} (hm : m ≤ n) (hl : L ≤ 1)
    (h : Stream.Room n (a*(b+1))) :
    (restrictedOverhead n m a b L : ℚ) ≤ (1+1/4096)^n := by
  have hx := h.1
  have hA := h.2
  set x := Nat.clog 2 (n+1) with hxdef
  set E := x*(a*b) + (40*x*x + 68*a*x) with hEdef
  have xp : 1 ≤ x := by omega
  have npow : n+1 ≤ 2^x := by rw [hxdef]; exact Nat.le_pow_clog (by decide) _
  have al : a ≤ n := by
    have t1 : a ≤ a*(b+1) := Nat.le_mul_of_pos_right _ (by omega)
    have t2 : a*(b+1) ≤ a*(b+1)*x := Nat.le_mul_of_pos_right _ (by omega)
    have t3 : a*(b+1)*x ≤ 1048576*(a*(b+1))*x :=
      Nat.mul_le_mul_right x (by nlinarith : a*(b+1) ≤ 1048576*(a*(b+1)))
    exact le_trans t1 (le_trans t2 (le_trans t3 hA))
  have prof : (n+1)^(a*b) ≤ 2^(x*(a*b)) := by
    simpa [pow_mul] using Nat.pow_le_pow_left npow (a*b)
  have ov := Stream.overhead_exp hm al hl xp npow
  have prod : (n+1)^(a*b) * Stream.overhead n m a L ≤ 2^E := by
    calc (n+1)^(a*b) * Stream.overhead n m a L
        ≤ 2^(x*(a*b)) * 2^(40*x*x + 68*a*x) := Nat.mul_le_mul prof ov
      _ = 2^E := by rw [hEdef, ← pow_add]
  have key : E ≤ 40*x*x + 68*(a*(b+1))*x := by
    rw [hEdef]
    have hb : b + 68 ≤ 68*(b+1) := by omega
    have e2 : 68*(a*(b+1))*x = a*x*(68*(b+1)) := by ring
    have e1 : x*(a*b) + (40*x*x + 68*a*x) = 40*x*x + a*x*(b+68) := by ring
    rw [e1, e2]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left (a*x) hb) _
  have slackE : 4096*E ≤ n := by
    have sl := Stream.slack h
    rw [← hxdef] at sl
    exact le_trans (Nat.mul_le_mul_left 4096 key) sl
  calc (restrictedOverhead n m a b L : ℚ)
      ≤ (((n+1)^(a*b) * Stream.overhead n m a L : ℕ) : ℚ) := by
        exact_mod_cast restrictedOverhead_le n m a b L
    _ ≤ (2^E : ℚ) := by exact_mod_cast prod
    _ ≤ (1+1/4096)^n := Stream.power_slack slackE

/-- **Restricted rate.** The leading sum times the profile count and the
recursion overhead is bounded by the after-slack base to the power `n`, when
the pre-overhead base `b0` bounds the leading sum and `b0*(1+1/4096) ≤ r`. -/
theorem restricted_rate (h : Stream.Room n (a*(b+1))) (hl : L ≤ 1) (hm : m ≤ n)
    (hn : n = m + p) {z b0 r : ℚ} (hb0 : 0 ≤ b0) (hr : b0*(1+1/4096) ≤ r)
    (hsum : specialSum z p m ≤ b0^(m+p)) :
    specialSum z p m * (restrictedOverhead n m a b L : ℚ) ≤ r^n := by
  have absorb := restricted_absorb hm hl h
  have ov0 : 0 ≤ (restrictedOverhead n m a b L : ℚ) := by positivity
  calc specialSum z p m * (restrictedOverhead n m a b L : ℚ)
      ≤ b0^(m+p) * (1+1/4096)^n :=
        mul_le_mul hsum absorb ov0 (pow_nonneg hb0 _)
    _ = b0^n * (1+1/4096)^n := by rw [← hn]
    _ = (b0*(1+1/4096))^n := by rw [mul_pow]
    _ ≤ r^n := pow_le_pow_left₀ (mul_nonneg hb0 (by norm_num)) hr _

/-- The zero table at 90% core: after-slack base `1.85`. -/
theorem restricted_zero90_slack (h : Stream.Room n (a*(b+1))) (hl : L ≤ 1)
    (hm : m ≤ n) (hn : n = m + p) (hp : 9*m ≤ p) :
    specialSum (1:ℚ) p m * (restrictedOverhead n m a b L : ℚ) ≤ (185/100)^n :=
  restricted_rate h hl hm hn (b0 := 46/25) (r := 185/100) (by norm_num) (by norm_num)
    (special_zero90 hp)

/-- `z = 2` at 90% core: after-slack base `1.875`. -/
theorem restricted_two90_slack (h : Stream.Room n (a*(b+1))) (hl : L ≤ 1)
    (hm : m ≤ n) (hn : n = m + p) (hp : 9*m ≤ p) :
    specialSum (2:ℚ) p m * (restrictedOverhead n m a b L : ℚ) ≤ (1875/1000)^n :=
  restricted_rate h hl hm hn (b0 := 187/100) (r := 1875/1000) (by norm_num) (by norm_num)
    (special_two90 hp)

/-- Eight types at 90% core, one-sided with `a = 8` or rectangular with
`ab = 64`: after-slack base `1.995`. -/
theorem restricted_eight90_slack (h : Stream.Room n (a*(b+1))) (hl : L ≤ 1)
    (hm : m ≤ n) (hn : n = m + p) (hp : 9*m ≤ p) :
    specialSum (8:ℚ) p m * (restrictedOverhead n m a b L : ℚ) ≤ (1995/1000)^n :=
  restricted_rate h hl hm hn (b0 := 249/125) (r := 1995/1000) (by norm_num) (by norm_num)
    (special_eight90 hp)

end ATSPCore
