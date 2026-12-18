import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Ring

namespace Erdos1160OddScalars

def rho : ℚ := 84/53
def sigma : ℚ := 23/10
def R : ℚ := 485/306

def tail (m : ℤ) : ℤ := 4117*m*m-930048*m-47416320

theorem coarse_gap_identity (m : ℚ) :
    (2*m^3/27-4*m^2/9) - (m^3/(8*rho^2)+(8/rho)*m^2+280*m) =
      m*(4117*m*m-930048*m-47416320)/169344 := by
  unfold rho
  ring

theorem tail_forward_diff (m : ℤ) :
    tail (m+1)-tail m = 4117*(2*m+1)-930048 := by
  unfold tail
  ring

theorem tail_strict_step {m : ℤ} (h : 269 ≤ m) : tail m < tail (m+1) := by
  have hh := tail_forward_diff m
  omega

theorem tail_positive {m : ℤ} (h : 269 ≤ m) : 0 < tail m := by
  have hs : 0 ≤ m-269 := by omega
  have hp : 0 ≤ 4117*(m-269)^2 := by positivity
  have hq : 0 ≤ 1284898*(m-269) := by positivity
  have he : tail m = 4117*(m-269)^2+1284898*(m-269)+311005 := by
    unfold tail
    ring
  linarith

def higman (m : ℤ) : ℤ :=
  let z := if m % 3 = 0 then -3 else if m % 3 = 1 then -2 else -1
  let r := (2*m+z)/3
  let d := (m-z)/3
  (r*r*d+r*d)/2-d*d-r*r

def cap (m : ℤ) : ℤ := ⌊((m : ℚ)-14/5)/rho⌋

def envelope (m A : ℤ) : ℚ :=
  let W := (A : ℚ)*R
  max ((m : ℚ)^3/sigma^2) (W^3/rho^2+((m : ℚ)-W)^3/sigma^2)/8

def overhead (A : ℤ) : ℚ := 8*(A : ℚ)+279+1/3

def checks (m : ℤ) : Prop :=
  let A := cap m
  let L := (higman m : ℚ)
  (A : ℚ)*R < (m : ℚ) ∧
  ⌊(m : ℚ)/sigma⌋ ≤ A ∧
  (m : ℚ)^3/(8*rho^2)+(m : ℚ)/3 < L ∧
  if m = 249 then
    A = 155 ∧
    envelope m (A-1)+overhead A*(m : ℚ) < L ∧
    ((A : ℚ)^3*R+281/100)/8+overhead A*((A : ℚ)*R+281/100) < L
  else envelope m A+overhead A*(m : ℚ) < L

theorem finite_window (m : ℤ) (ha : 248 ≤ m) (hb : m ≤ 268) : checks m := by
  unfold checks
  interval_cases m <;> decide +kernel

theorem power_controls :
    (2:ℕ)^84 < 3^53 ∧ (3:ℕ)^5 < 2^8 ∧ (3:ℕ)^306 < 2^485 ∧
    (2:ℕ)^23 < 5^10 ∧ (2:ℕ)^14 < 7^5 ∧ (7:ℕ)^100 < 2^281 ∧
    (3:ℕ)^155*7 < 2^249 ∧ (2:ℕ)^249 < 3^155*11 := by
  decide +kernel

def familyNumerator (a : ℚ) : ℚ :=
  1907361*a^4-11854080*a^3-60472152*a^2+97123984*a+47640640

theorem family_tail_identity (a : ℚ) :
    (a-2)*(2*((rho*a)^3-12*(rho*a)-16)/27-(8/5)*a)-a^4/5 =
      familyNumerator a/20098395 := by
  unfold rho familyNumerator
  ring

theorem family_tail_positive {a : ℚ} (ha : 10 ≤ a) :
    0 < (a-2)*(2*((rho*a)^3-12*(rho*a)-16)/27-(8/5)*a)-a^4/5 := by
  rw [family_tail_identity]
  have hx : 0 ≤ a-10 := sub_nonneg.mpr ha
  have hshift : familyNumerator a =
       1907361*(a-10)^4+64440360*(a-10)^3+728322048*(a-10)^2+
       2960900944*(a-10)+2191195280 := by
    unfold familyNumerator
    ring
  rw [hshift]
  positivity

def familySum (a : ℕ) : ℕ := ∑ d ∈ Finset.Icc 1 a, 3^(d*a*(a-d)/2+d*d)

theorem family_small_bounds :
    3*3^((3:ℕ)^3/8) < 2^9 ∧
    4*3^((4:ℕ)^3/8)+1 < 2^18 ∧
    familySum 5 < 2^44 ∧ familySum 6 < 2^66 ∧
    familySum 7 < 2^116 ∧ familySum 8 < 2^189 ∧ familySum 9 < 2^235 := by
  unfold familySum
  decide +kernel

theorem exceptional_family_exponent : higman 12 = 66 ∧
    (66 : ℚ) ≤ 2*13^3/27-4*13^2/9 := by
  decide +kernel

end Erdos1160OddScalars
